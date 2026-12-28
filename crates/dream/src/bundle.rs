use crate::cli::Options;
use crate::driver::Project;
use crate::modules::Stamp;
use dream_base::apple::System;
use dream_link::{Seal, sha256};
use dream_obj::{Os, Target};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

const ENDING: &str = "app";
const DESCRIPTION: &str = "Info.plist";
const ICON: &str = "icon.png";
const ICON_IN_BUNDLE: &str = "AppIcon.png";
const SEAL_FOLDER: &str = "_CodeSignature";
const SEAL: &str = "CodeResources";
const FOLDER_OF_FRAMEWORKS: &str = "Frameworks";
const LEFT_BY_FINDER: &str = ".DS_Store";
const HEAD: &str = "<?xml version=\"1.0\" encoding=\"UTF-8\"?>\n<!DOCTYPE plist PUBLIC \"-//Apple//DTD PLIST 1.0//EN\" \"http://www.apple.com/DTDs/PropertyList-1.0.dtd\">\n<plist version=\"1.0\">\n<dict>\n";
const TAIL: &str = "</dict>\n</plist>\n";
const RULES: &str = "\t<key>rules</key>\n\t<dict><key>^.*</key><true/></dict>\n\t<key>rules2</key>\n\t<dict>\n\t\t<key>^(.*/)?\\.DS_Store$</key>\n\t\t<dict><key>omit</key><true/><key>weight</key><real>2000</real></dict>\n\t\t<key>^.*</key>\n\t\t<true/>\n\t\t<key>^Info\\.plist$</key>\n\t\t<dict><key>omit</key><true/><key>weight</key><real>20</real></dict>\n\t</dict>\n";
const SIGNATURE_OF_PNG: &[u8] = b"\x89PNG\r\n\x1a\n";
const SIDE_OF_ICON: u32 = 1024;
const PNG_WITHOUT_ALPHA: [u8; 2] = [2, 3];
const EVERY_WAY_UP: &str = "<array><string>UIInterfaceOrientationPortrait</string><string>UIInterfaceOrientationPortraitUpsideDown</string><string>UIInterfaceOrientationLandscapeLeft</string><string>UIInterfaceOrientationLandscapeRight</string></array>";

fn is_bundle(output: &Path) -> bool {
    output.extension().is_some_and(|e| e == ENDING)
}
fn stem(bundle: &Path) -> &str {
    bundle.file_stem().and_then(|s| s.to_str()).unwrap_or("app")
}

pub fn check(o: &Options) -> Result<(), String> {
    match o.output.as_deref().filter(|f| is_bundle(f)) {
        Some(file) if !o.target.os.is_ios() => Err(format!("{} would be a bundle, and those are made for {} and {} only", file.display(), Target::A64_IOS, Target::A64_IOS_SIMULATOR)),
        Some(file) if file.is_file() => Err(format!("{} is a file, and a bundle is a folder", file.display())),
        _ => Ok(()),
    }
}

pub fn program_in(o: &Options, output: PathBuf) -> PathBuf {
    if o.target.os.is_ios() && is_bundle(&output) { output.join(stem(&output)) } else { output }
}

fn bundle_around(o: &Options, program: &Path) -> Option<PathBuf> {
    let asked = o.output.as_deref().filter(|f| o.target.os.is_ios() && is_bundle(f))?;
    (program.parent() == Some(asked)).then(|| asked.to_owned())
}

pub fn stamps(o: &Options) -> Vec<Stamp> {
    if !o.output.as_deref().is_some_and(|f| o.target.os.is_ios() && is_bundle(f)) {
        return vec![];
    }
    Project::locate(o).into_iter().flat_map(|p| [DESCRIPTION, ICON].map(|f| p.modules_root.join(f))).map(|f| Stamp::of(&f)).collect()
}

pub fn made_around(o: &Options, program: &Path) -> Vec<PathBuf> {
    let made = |bundle: PathBuf| vec![bundle.join(DESCRIPTION), bundle.join(ICON_IN_BUNDLE), bundle.join(SEAL_FOLDER).join(SEAL)];
    bundle_around(o, program).map_or(vec![], made)
}

fn without_comments(text: &str) -> String {
    let mut out = String::new();
    let mut rest = text;
    while let Some((before, after)) = rest.split_once("<!--") {
        out += before;
        rest = after.split_once("-->").map_or("", |a| a.1);
    }
    out + rest
}

fn element(text: &str) -> Option<(&str, &str)> {
    let mut depth = 0usize;
    let mut at = 0;
    loop {
        let open = at + text[at..].find('<')?;
        let close = open + text[open..].find('>')? + 1;
        let tag = &text[open..close];
        if tag.starts_with("</") {
            depth = depth.checked_sub(1)?;
        } else if !tag.ends_with("/>") {
            depth += 1;
        }
        at = close;
        if depth == 0 {
            return Some((text[..at].trim(), &text[at..]));
        }
    }
}

fn entries(text: &str) -> Option<BTreeMap<String, String>> {
    let text = without_comments(text);
    let (_, inside) = text.split_once("<plist")?.1.split_once('>')?;
    let (dictionary, _) = element(inside)?;
    if dictionary == "<dict/>" {
        return Some(BTreeMap::new());
    }
    let mut rest = dictionary.strip_prefix("<dict>")?.strip_suffix("</dict>")?.trim_start();
    let mut all = BTreeMap::new();
    while !rest.is_empty() {
        let (key, after) = rest.strip_prefix("<key>")?.split_once("</key>")?;
        let (value, after) = element(after)?;
        all.insert(key.trim().to_owned(), value.to_owned());
        rest = after.trim_start();
    }
    Some(all)
}

fn text_of(entries: &BTreeMap<String, String>, key: &str) -> Result<String, String> {
    let text = entries.get(key).and_then(|v| v.strip_prefix("<string>")?.strip_suffix("</string>")).map(str::trim);
    text.filter(|t| !t.is_empty()).map(str::to_owned).ok_or_else(|| format!("`{key}` in {DESCRIPTION} has to be a text"))
}

fn text(value: &str) -> String {
    format!("<string>{}</string>", value.replace('&', "&amp;").replace('<', "&lt;").replace('>', "&gt;"))
}
fn list(values: &[&str]) -> String {
    format!("<array>{}</array>", values.iter().map(|v| text(v)).collect::<String>())
}

fn usual(name: &str, o: &Options, has_icon: bool) -> BTreeMap<String, String> {
    let (platform, kit) = if o.target.os == Os::Ios { ("iPhoneOS", "iphoneos") } else { ("iPhoneSimulator", "iphonesimulator") };
    let [oldest, built_for] = [o.systems.oldest(System::Ios), o.systems.sdk(System::Ios)].map(|v| v.to_string());
    let part: String = name.chars().map(|c| if c.is_ascii_alphanumeric() || c == '-' { c } else { '-' }).collect();
    let mut all = vec![
        ("CADisableMinimumFrameDurationOnPhone", "<true/>".into()),
        ("CFBundleDevelopmentRegion", text("en")),
        ("CFBundleDisplayName", text(name)),
        ("CFBundleExecutable", text(name)),
        ("CFBundleIdentifier", text(&format!("dream.app.{part}"))),
        ("CFBundleInfoDictionaryVersion", text("6.0")),
        ("CFBundleName", text(name)),
        ("CFBundlePackageType", text("APPL")),
        ("CFBundleShortVersionString", text("1.0")),
        ("CFBundleSupportedPlatforms", list(&[platform])),
        ("CFBundleVersion", text("1")),
        ("DTPlatformName", text(kit)),
        ("DTPlatformVersion", text(&built_for)),
        ("DTSDKName", text(&format!("{kit}{built_for}"))),
        ("LSRequiresIPhoneOS", "<true/>".into()),
        ("MinimumOSVersion", text(&oldest)),
        ("UIApplicationSceneManifest", "<dict><key>UIApplicationSupportsMultipleScenes</key><false/></dict>".into()),
        ("UIApplicationSupportsIndirectInputEvents", "<true/>".into()),
        ("UIDeviceFamily", "<array><integer>1</integer><integer>2</integer></array>".into()),
        ("UILaunchScreen", "<dict/>".into()),
        ("UIRequiredDeviceCapabilities", list(&["arm64"])),
        ("UISupportedInterfaceOrientations", EVERY_WAY_UP.into()),
    ];
    if has_icon {
        let icons = format!("<dict><key>CFBundlePrimaryIcon</key><dict><key>CFBundleIconFiles</key>{}</dict></dict>", list(&[ICON_IN_BUNDLE.trim_end_matches(".png")]));
        all.extend([("CFBundleIcons", icons.clone()), ("CFBundleIcons~ipad", icons)]);
    }
    all.into_iter().map(|(k, v)| (k.to_owned(), v)).collect()
}

fn check_icon(bytes: &[u8]) -> Result<(), String> {
    let number = |at: usize| bytes.get(at..at + 4).map(|b| u32::from_be_bytes(b.try_into().unwrap()));
    if !bytes.starts_with(SIGNATURE_OF_PNG) || number(16) != Some(SIDE_OF_ICON) || number(20) != Some(SIDE_OF_ICON) {
        return Err(format!("{ICON} has to be a PNG of {SIDE_OF_ICON} by {SIDE_OF_ICON} points"));
    }
    if !bytes.get(25).is_some_and(|c| PNG_WITHOUT_ALPHA.contains(c)) {
        return Err(format!("{ICON} has transparent parts or no colours; an icon of iOS is a filled square of RGB"));
    }
    Ok(())
}

fn files_in(folder: &Path, from: &str, all: &mut BTreeMap<String, PathBuf>) -> std::io::Result<()> {
    for entry in std::fs::read_dir(folder)? {
        let entry = entry?;
        let name = format!("{from}{}", entry.file_name().to_string_lossy());
        if entry.file_type()?.is_dir() {
            files_in(&entry.path(), &format!("{name}/"), all)?;
        } else if entry.file_name() != LEFT_BY_FINDER {
            all.insert(name, entry.path());
        }
    }
    Ok(())
}

fn base64(bytes: &[u8]) -> String {
    const LETTERS: &[u8; 64] = b"ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
    let group = |c: &[u8]| {
        let word = (0..3).fold(0u32, |w, i| w << 8 | c.get(i).copied().unwrap_or(0) as u32);
        (0..4).map(move |i| if i <= c.len() { LETTERS[(word >> (18 - 6 * i) & 63) as usize] as char } else { '=' }).collect::<String>()
    };
    bytes.chunks(3).map(group).collect()
}

pub fn prepare(o: &Options, program: &Path) -> Result<Option<Seal>, String> {
    let Some(bundle) = bundle_around(o, program) else { return Ok(None) };
    let project = Project::locate(o)?;
    let name = stem(&bundle);
    let cannot = |what: &Path| {
        let what = what.display().to_string();
        move |e: std::io::Error| format!("cannot write {what}: {e}")
    };
    let icon = match std::fs::read(project.modules_root.join(ICON)) {
        Ok(bytes) => Some(bytes),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => None,
        Err(e) => return Err(format!("cannot read {ICON}: {e}")),
    };
    icon.as_deref().map(check_icon).transpose()?;
    let mut description = usual(name, o, icon.is_some());
    let given = project.modules_root.join(DESCRIPTION);
    match std::fs::read(&given) {
        Ok(bytes) => {
            let own = String::from_utf8(bytes).ok().and_then(|t| entries(&t));
            description.extend(own.ok_or_else(|| format!("{} is no property list of XML with a dictionary; `plutil -convert xml1` makes one of the binary form", given.display()))?);
        }
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => {}
        Err(e) => return Err(format!("cannot read {}: {e}", given.display())),
    }
    let identifier = text_of(&description, "CFBundleIdentifier")?;
    if !identifier.chars().all(|c| c.is_ascii_alphanumeric() || c == '-' || c == '.') {
        return Err(format!("`CFBundleIdentifier` is `{identifier}`, and may have only letters, digits, `-` and `.`"));
    }
    if text_of(&description, "CFBundleExecutable")? != text(name)["<string>".len()..].trim_end_matches("</string>") {
        return Err(format!("`CFBundleExecutable` in {DESCRIPTION} has to be `{name}`, the name of the bundle"));
    }
    let written = HEAD.to_owned() + &description.iter().map(|(k, v)| format!("\t<key>{k}</key>\n\t{v}\n")).collect::<String>() + TAIL;

    let seal_folder = bundle.join(SEAL_FOLDER);
    std::fs::create_dir_all(&seal_folder).map_err(cannot(&seal_folder))?;
    let put = |at: PathBuf, bytes: &[u8]| crate::own_program::write_beside(&at, bytes).map(|_| ());
    put(bundle.join(DESCRIPTION), written.as_bytes())?;
    let place_of_icon = bundle.join(ICON_IN_BUNDLE);
    match &icon {
        Some(bytes) => put(place_of_icon, bytes)?,
        None if place_of_icon.exists() => std::fs::remove_file(&place_of_icon).map_err(cannot(&place_of_icon))?,
        None => {}
    }
    if bundle.join(FOLDER_OF_FRAMEWORKS).exists() {
        return Err(format!("{} holds frameworks of its own, and this compiler cannot sign those", bundle.display()));
    }
    let mut files = BTreeMap::new();
    files_in(&bundle, "", &mut files).map_err(|e| format!("cannot read {}: {e}", bundle.display()))?;
    let is_sealed = |f: &str| f != name && f != DESCRIPTION && !f.starts_with(SEAL_FOLDER);
    let mut resources = HEAD.to_owned() + "\t<key>files</key>\n\t<dict/>\n\t<key>files2</key>\n\t<dict>\n";
    for (file, at) in files.iter().filter(|f| is_sealed(f.0)) {
        let bytes = std::fs::read(at).map_err(|e| format!("cannot read {}: {e}", at.display()))?;
        let shown = text(file);
        let shown = &shown["<string>".len()..shown.len() - "</string>".len()];
        resources += &format!("\t\t<key>{shown}</key>\n\t\t<dict><key>hash2</key><data>{}</data></dict>\n", base64(&sha256(&bytes)));
    }
    resources += &format!("\t</dict>\n{RULES}{TAIL}");
    put(seal_folder.join(SEAL), resources.as_bytes())?;
    Ok(Some(Seal { identifier, description: sha256(written.as_bytes()), resources: sha256(resources.as_bytes()) }))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_description_is_read_and_what_it_says_wins() {
        let own = entries("<?xml version=\"1.0\"?>\n<plist version=\"1.0\"><dict><!-- <key>a</key> --><key>CFBundleVersion</key> <string>7</string>\n<key>Deep</key><dict><key>x</key><array><dict/><true/></array></dict><key>On</key><true/></dict></plist>").unwrap();
        assert_eq!(own.keys().collect::<Vec<_>>(), ["CFBundleVersion", "Deep", "On"]);
        assert_eq!(own["Deep"], "<dict><key>x</key><array><dict/><true/></array></dict>");
        assert_eq!(text_of(&own, "CFBundleVersion").unwrap(), "7");
        assert!(text_of(&own, "On").is_err());
        for wrong in ["bplist00", "<plist><array/></plist>", "<plist><dict><key>a</key></dict></plist>", "<plist><dict><key>a</key><dict></plist>"] {
            assert!(entries(wrong).is_none(), "{wrong}");
        }
    }

    #[test]
    fn digests_are_written_like_everybody_writes_them() {
        let known = [("", ""), ("f", "Zg=="), ("fo", "Zm8="), ("foo", "Zm9v"), ("foob", "Zm9vYg==")];
        known.iter().for_each(|(from, to)| assert_eq!(base64(from.as_bytes()), *to));
    }
}
