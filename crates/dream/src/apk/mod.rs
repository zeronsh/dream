mod p256;
mod resources;
mod sign;
mod xml;
mod zip;

use crate::cli::{Engine, Options};
use crate::driver::Project;
use crate::foreign::android;
use crate::modules::Stamp;
use dream_link::{Needs, sha256};
use dream_obj::{Arch, Os, Target};
use p256::Key;
use resources::{Kind, number, table};
use std::io::{ErrorKind, Read, Write};
use std::path::{Path, PathBuf};
use xml::Element;
use zip::{File, Zip};

const ENDING: &str = "apk";
pub const PROGRAM: &str = "libmain.so";
const MANIFEST: &str = "AndroidManifest.xml";
const RESOURCES: &str = "resources.arsc";
const ICON: &str = "icon.png";
const PICTURE: &str = "res/picture.png";
const FRONT: &str = "res/front.xml";
const SHAPE: &str = "res/icon.xml";
const PAGE: usize = 1 << 14;
const NEWEST: &str = "36";
const ACTIVITY: &str = "android.app.NativeActivity";
const SIGNATURE_OF_PNG: &[u8] = b"\x89PNG\r\n\x1a\n";
const LEAST_SIDE: u32 = 192;
const KEY: &str = "DREAM_ANDROID_KEY";
const EVERY_CHANGE: &str = "mcc|mnc|locale|touchscreen|keyboard|keyboardHidden|navigation|orientation|screenLayout|uiMode|screenSize|smallestScreenSize|density|layoutDirection|colorMode|fontScale|fontWeightAdjustment|grammaticalGender";
const ONE_OF_EACH: [&str; 2] = ["application", "uses-sdk"];

pub fn is_package(output: &Path) -> bool {
    output.extension().is_some_and(|e| e == ENDING)
}

pub fn is_app(o: &Options) -> bool {
    o.target.os == Os::Android && o.output.as_deref().is_some_and(is_package)
}

pub fn check(o: &Options) -> Result<(), String> {
    match o.output.as_deref().filter(|f| is_package(f)) {
        Some(file) if o.target.os != Os::Android => Err(format!("{} would be a package of Android, and those are made for {} and {} only", file.display(), Target::A64_ANDROID, Target::X64_ANDROID)),
        _ => Ok(()),
    }
}

pub fn stamps(o: &Options) -> Vec<Stamp> {
    if !is_app(o) {
        return vec![];
    }
    let given = Project::locate(o).map(|p| [MANIFEST, ICON].map(|f| p.modules_root.join(f)));
    given.into_iter().flatten().chain(place_of_key().ok()).map(|f| Stamp::of(&f)).collect()
}

fn read(file: &Path) -> Result<Option<Vec<u8>>, String> {
    match std::fs::read(file) {
        Ok(bytes) => Ok(Some(bytes)),
        Err(e) if e.kind() == ErrorKind::NotFound => Ok(None),
        Err(e) => Err(format!("cannot read {}: {e}", file.display())),
    }
}

fn place_of_key() -> Result<PathBuf, String> {
    if let Some(given) = std::env::var_os(KEY) {
        return Ok(given.into());
    }
    let set = |name: &str| std::env::var_os(name).map(PathBuf::from).filter(|p| p.is_absolute());
    let folder = set("XDG_DATA_HOME").or_else(|| set("LOCALAPPDATA")).or_else(|| set("HOME").map(|h| h.join(".local/share")));
    folder.map(|f| f.join("dream").join("android.key")).ok_or_else(|| format!("there is no home folder that could keep the key which signs a package; {KEY} names a file for it"))
}

fn chance() -> [u8; 32] {
    use std::hash::{BuildHasher, RandomState};
    let mut seed = [0; 32];
    if std::fs::File::open("/dev/urandom").and_then(|mut f| f.read_exact(&mut seed)).is_err() {
        seed.fill(0);
    }
    let more: Vec<u8> = (0..8).flat_map(|i| RandomState::new().hash_one(i).to_le_bytes()).collect();
    sha256(&[&seed[..], &more].concat())
}

fn written_key(text: &str) -> Option<Key> {
    let digits = text.trim();
    let bytes = (digits.len() == 64 && digits.is_ascii()).then(|| (0..32).map(|i| u8::from_str_radix(&digits[2 * i..2 * i + 2], 16).ok()).collect::<Option<Vec<u8>>>())??;
    Key::of(&bytes.try_into().ok()?)
}

fn key() -> Result<Key, String> {
    let place = place_of_key()?;
    loop {
        if let Some(bytes) = read(&place)? {
            let key = std::str::from_utf8(&bytes).ok().and_then(written_key);
            return key.ok_or_else(|| format!("{} holds no key: that is 64 hexadecimal digits, and without the file a new one is made", place.display()));
        }
        let text: String = chance().iter().map(|b| format!("{b:02x}")).collect();
        let cannot = |e: std::io::Error| format!("cannot write the key {}: {e}", place.display());
        if let Some(folder) = place.parent() {
            std::fs::create_dir_all(folder).map_err(cannot)?;
        }
        let passing = place.with_added_extension(std::process::id().to_string());
        let mut how = std::fs::OpenOptions::new();
        how.write(true).create(true).truncate(true);
        #[cfg(unix)]
        std::os::unix::fs::OpenOptionsExt::mode(&mut how, 0o600);
        how.open(&passing).and_then(|mut f| f.write_all(text.as_bytes())).map_err(cannot)?;
        let kept = std::fs::hard_link(&passing, &place);
        let kept = if place.exists() { Ok(()) } else { kept.or_else(|_| std::fs::rename(&passing, &place)) };
        let _ = std::fs::remove_file(&passing);
        kept.map_err(cannot)?;
    }
}

fn identifier(name: &str) -> String {
    let part: String = name.chars().map(|c| if c.is_ascii_alphanumeric() { c.to_ascii_lowercase() } else { '_' }).collect();
    let part = part.trim_start_matches(|c: char| !c.is_ascii_alphabetic());
    format!("dream.app.{}", if part.is_empty() { "program" } else { part })
}

fn usual(name: &str, is_debug: bool, has_icon: bool) -> Element {
    let one = |name: &str, attributes: &[(&str, &str)]| Element::new(name, attributes, vec![]);
    let starts = Element::new("intent-filter", &[], vec![one("action", &[("android:name", "android.intent.action.MAIN")]), one("category", &[("android:name", "android.intent.category.LAUNCHER")])]);
    let library = one("meta-data", &[("android:name", "android.app.lib_name"), ("android:value", "main")]);
    let activity = Element::new("activity", &[("android:name", ACTIVITY), ("android:exported", "true"), ("android:launchMode", "singleTask"), ("android:configChanges", EVERY_CHANGE)], vec![library, starts]);
    let mut application = Element::new("application", &[("android:label", name), ("android:hasCode", "false"), ("android:extractNativeLibs", "false"), ("android:enableOnBackInvokedCallback", "false"), ("android:theme", "@android:style/Theme.DeviceDefault.NoActionBar")], vec![activity]);
    if is_debug {
        application.attributes.push(("android:debuggable".into(), "true".into()));
    }
    if has_icon {
        application.attributes.push(("android:icon".into(), "@mipmap/icon".into()));
    }
    let levels = one("uses-sdk", &[("android:minSdkVersion", &android::OLDEST.to_string()), ("android:targetSdkVersion", NEWEST)]);
    let net = one("uses-permission", &[("android:name", "android.permission.INTERNET")]);
    Element::new("manifest", &[("package", &identifier(name)), ("android:versionCode", "1"), ("android:versionName", "1.0")], vec![levels, net, application])
}

fn joined(mut all: Element, own: Element) -> Element {
    all.take_attributes(&own);
    for mut part in own.children {
        let Some(old) = ONE_OF_EACH.contains(&part.name.as_str()).then(|| all.child(&part.name)).flatten() else {
            if !all.children.contains(&part) {
                all.children.push(part);
            }
            continue;
        };
        old.take_attributes(&part);
        for piece in part.children.drain(..) {
            let is_main = piece.name == "activity" && piece.get("android:name") == Some(ACTIVITY);
            match old.child("activity").filter(|_| is_main) {
                Some(activity) => {
                    activity.take_attributes(&piece);
                    activity.children.extend(piece.children);
                }
                None => old.children.push(piece),
            }
        }
    }
    all
}

fn check_manifest(m: &Element) -> Result<(), String> {
    if m.name != "manifest" {
        return Err(format!("the first element is `<{}>`, and has to be `<manifest>`", m.name));
    }
    let name = m.get("package").unwrap_or("");
    let is_part = |p: &str| p.starts_with(|c: char| c.is_ascii_alphabetic()) && p.chars().all(|c| c.is_ascii_alphanumeric() || c == '_');
    if !name.contains('.') || !name.split('.').all(is_part) {
        return Err(format!("`package` is `{name}`, and has to be two or more words of letters, digits and `_` with `.` between them"));
    }
    let least = m.children.iter().find(|c| c.name == "uses-sdk").and_then(|c| c.get("android:minSdkVersion")).and_then(|v| v.parse::<u32>().ok());
    if least.is_none_or(|l| l < android::OLDEST) {
        return Err(format!("programs of Dream run on Android from level {} on, so `android:minSdkVersion` cannot be lower", android::OLDEST));
    }
    Ok(())
}

fn check_icon(bytes: &[u8]) -> Result<(), String> {
    let number = |at: usize| bytes.get(at..at + 4).map(|b| u32::from_be_bytes(b.try_into().unwrap()));
    if !bytes.starts_with(SIGNATURE_OF_PNG) || number(16) != number(20) || number(16).is_none_or(|n| n < LEAST_SIDE) {
        return Err(format!("{ICON} has to be a PNG that is as wide as high, and at least {LEAST_SIDE} points"));
    }
    Ok(())
}

fn shapes_of_icon() -> [Element; 2] {
    let shape = Element::new("adaptive-icon", &[], vec![Element::new("background", &[("android:drawable", "#ffffffff")], vec![]), Element::new("foreground", &[("android:drawable", "@drawable/front")], vec![])]);
    let front = Element::new("inset", &[("android:drawable", "@drawable/picture"), ("android:inset", "16.67%")], vec![]);
    [shape, front]
}

pub fn package(o: &Options, needs: &Needs<'_>, program: &[u8], output: &Path) -> Result<Vec<u8>, String> {
    let project = Project::locate(o)?;
    let name = output.file_stem().and_then(|s| s.to_str()).unwrap_or("app");
    let icon = read(&project.modules_root.join(ICON))?;
    icon.as_deref().map(check_icon).transpose()?;
    let given = project.modules_root.join(MANIFEST);
    let wrong = |e: String| format!("{}: {e}", given.display());
    let mut manifest = usual(name, o.engine != Engine::Optimizing, icon.is_some());
    if let Some(bytes) = read(&given)? {
        let text = String::from_utf8(bytes).map_err(|_| wrong("this is no text in UTF-8".into()))?;
        let own = xml::read(&text).map_err(wrong)?;
        check_manifest(&joined(Element::new(&own.name, &[("package", "a.b")], manifest.children.clone()), Element::default())).map_err(wrong)?;
        manifest = joined(manifest, own);
    }
    check_manifest(&manifest).map_err(wrong)?;

    let drawables = Kind { name: "drawable", has_no_density: true, files: vec![("front", FRONT), ("picture", PICTURE)] };
    let kinds = [Kind { name: "mipmap", has_no_density: false, files: vec![("icon", SHAPE)] }, drawables];
    let known = [("mipmap/icon", number(0, 0)), ("drawable/front", number(1, 0)), ("drawable/picture", number(1, 1))];
    let known: &[_] = if icon.is_some() { &known } else { &[] };
    let manifest_written = xml::write(&manifest, known).map_err(wrong)?;
    let [shape, front] = shapes_of_icon().map(|e| xml::write(&e, &known));
    let (shape, front) = if icon.is_some() { (shape?, front?) } else { (vec![], vec![]) };
    let resources = table(manifest.get("package").unwrap_or(""), &kinds);

    let folder = match o.target.arch {
        Arch::A64 => "lib/arm64-v8a",
        _ => "lib/x86_64",
    };
    let mut libraries = vec![(format!("{folder}/{PROGRAM}"), program.to_vec())];
    for library in needs.libraries {
        let Some(found) = android::find(&o.library_path, library.name.as_str(), o.target) else { continue };
        let bytes = std::fs::read(&found).map_err(|e| format!("cannot read {}: {e}", found.display()))?;
        libraries.push((format!("{folder}/{}", library.file), bytes));
    }
    let mut files = vec![File { name: MANIFEST, bytes: &manifest_written, alignment: 4 }];
    if let Some(icon) = &icon {
        let parts = [(RESOURCES, &resources), (SHAPE, &shape), (FRONT, &front), (PICTURE, icon)];
        files.extend(parts.map(|(name, bytes)| File { name, bytes, alignment: 4 }));
    }
    files.extend(libraries.iter().map(|(name, bytes)| File { name, bytes, alignment: PAGE }));
    sign::sealed(&Zip::of(&files)?, &key()?)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn what_a_manifest_says_wins_over_what_is_usual() {
        let own = xml::read("<manifest xmlns:android='http://schemas.android.com/apk/res/android' package='org.notes' android:versionCode='7'><uses-permission android:name='android.permission.INTERNET'/><uses-permission android:name='android.permission.CAMERA'/><application android:label='Notes'><activity android:name='android.app.NativeActivity' android:screenOrientation='portrait'><intent-filter/></activity><service android:name='a.B'/></application></manifest>").unwrap();
        let all = joined(usual("My app", true, false), own);
        check_manifest(&all).unwrap();
        assert_eq!((all.get("package"), all.get("android:versionCode"), all.get("android:versionName")), (Some("org.notes"), Some("7"), Some("1.0")));
        let names: Vec<&str> = all.children.iter().map(|c| c.name.as_str()).collect();
        assert_eq!(names, ["uses-sdk", "uses-permission", "application", "uses-permission"]);
        let application = &all.children[2];
        assert_eq!((application.get("android:label"), application.get("android:hasCode")), (Some("Notes"), Some("false")));
        assert_eq!(application.children.len(), 2);
        assert_eq!((application.children[0].children.len(), application.children[0].get("android:screenOrientation"), application.children[0].get("android:exported")), (3, Some("portrait"), Some("true")));
        assert_eq!(identifier("My 2nd-App"), "dream.app.my_2nd_app");
        let old = joined(all, xml::read("<manifest><uses-sdk android:minSdkVersion='21'/></manifest>").unwrap());
        assert!(check_manifest(&old).unwrap_err().starts_with("programs of Dream run on Android from level 29 on"));
    }
}
