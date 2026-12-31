#[cfg(test)]
mod tests {
    use crate::modules::{Loaded, Loader};
    use dream_base::par::par_for;
    use dream_base::{FxHashMap, Hash128};
    use dream_obj::Target;
    use dream_thir::{Bodies, Body, DefId, Program, Ty};
    use std::path::{Path, PathBuf};
    use std::sync::Mutex;
    use std::sync::atomic::{AtomicUsize, Ordering};

    fn programs() -> Vec<PathBuf> {
        let root = Path::new(env!("CARGO_MANIFEST_DIR")).join("../..");
        let mut found = vec![];
        for dir in ["tests/run", "examples"] {
            let files = std::fs::read_dir(root.join(dir)).unwrap().flatten().map(|e| e.path());
            found.extend(files.filter(|p| p.extension().is_some_and(|e| e == "dream") && p.with_extension("expect").exists()));
        }
        found.sort();
        found
    }

    const TOGETHER: usize = 24;

    fn load(files: &[PathBuf]) -> Loaded {
        let mut loader = Loader::new(files[0].parent().unwrap(), None, Loaded::default());
        let named: Vec<(PathBuf, String)> = files.iter().enumerate().map(|(i, f)| (f.clone(), format!("p{i}"))).collect();
        loader.load(&named, &[]).unwrap();
        let Loaded { asts, sources, .. } = &mut loader.loaded;
        assert!(dream_expand::expand(asts, sources).is_empty());
        loader.loaded
    }

    fn compare(files: &[PathBuf]) {
        let loaded = load(files);
        let (program, diags) = dream_sema::check(&loaded.asts, &loaded.sources, dream_sema::Options { check_all: true, ..Default::default() });
        if !diags.is_empty() {
            assert!(files.len() > 1, "{}: {}", files[0].display(), diags[0].msg);
            let (some, others) = files.split_at(files.len() / 2);
            return [some, others].into_iter().for_each(compare);
        }
        let (session, _) = dream_sema::Session::new(&loaded.asts, &loaded.sources);
        let module_of = |at: usize| loaded.sources.files[loaded.asts[at].file.0.0 as usize].module.clone();
        let roots: Vec<usize> = (0..files.len()).map(|i| (0..loaded.asts.len()).find(|at| module_of(*at) == format!("p{i}")).unwrap()).collect();
        let reached = crate::programs::Reached::new(&loaded.sources, &loaded.asts, &roots).files;
        for (i, file) in files.iter().enumerate() {
            let module = format!("p{i}");
            let modules = reached[i].0.iter().map(module_of).collect();
            let name = format!("{module}.main");
            let main = program.fns.keys().copied().find(|d| program.path(*d) == name);
            assert!(main.is_some(), "{}", file.display());
            let of_this = |p: &Program| {
                let mut p = p.clone();
                crate::programs::narrow(&mut p, main, &modules);
                p
            };
            let mut sources = loaded.sources.clone();
            let is_other = |m: &str| !modules.contains(m) && !m.starts_with("std.") && m != "std";
            std::sync::Arc::make_mut(&mut sources.files).iter_mut().filter(|f| is_other(&f.module)).for_each(|f| f.path = PathBuf::new());
            let (eager, untested) = dream_lower::lower(&of_this(&program), &sources, Default::default());
            let on_demand = Program { made_here: program.made_here.clone(), ..of_this(session.program()) };
            let (late, diags) = dream_lower::lower_with(&on_demand, &session, &sources, Default::default());
            assert!(diags.len() == untested.len() && diags.iter().all(|d| d.code == "E0900"), "{}: {untested:?} {diags:?}", file.display());
            assert!(eager.to_string() == late.to_string(), "{}", file.display());
        }
    }

    #[test]
    fn checking_on_demand_lowers_to_the_same_program() {
        let programs = programs();
        let groups: Vec<&[PathBuf]> = programs.chunk_by(|a, b| a.parent() == b.parent()).flat_map(|of| of.chunks(TOGETHER)).collect();
        par_for(groups.len(), 1, |i| compare(groups[i]));
        assert!(programs.len() > 700, "{}", programs.len());
    }

    #[derive(Default)]
    struct Shaders {
        all: Mutex<FxHashMap<Hash128, &'static [u8]>>,
        made: AtomicUsize,
    }

    struct Keeping<'a> {
        session: &'a dream_sema::Session<'a>,
        shaders: &'a Shaders,
    }
    impl Bodies for Keeping<'_> {
        fn body(&self, d: DefId) -> Option<&Body> {
            self.session.body(d)
        }
        fn hidden(&self, d: DefId) -> Option<Ty> {
            self.session.hidden(d)
        }
        fn finished_shader(&self, key: Hash128) -> Option<&[u8]> {
            self.shaders.all.lock().unwrap().get(&key).copied()
        }
        fn keep_shader(&self, key: Hash128, finished: &[u8]) {
            self.shaders.made.fetch_add(1, Ordering::Relaxed);
            self.shaders.all.lock().unwrap().insert(key, Box::leak(finished.into()));
        }
    }

    fn shaders_made(file: &Path, text: &str, shaders: &Shaders, opts: &dream_lower::Opts) -> usize {
        std::fs::write(file, text).unwrap();
        let loaded = load(&[file.to_owned()]);
        let (session, diags) = dream_sema::Session::new(&loaded.asts, &loaded.sources);
        assert!(diags.is_empty(), "{}", diags[0].msg);
        shaders.made.store(0, Ordering::Relaxed);
        let (kept, diags) = dream_lower::lower_with(session.program(), &Keeping { session: &session, shaders }, &loaded.sources, *opts);
        assert!(diags.is_empty(), "{}", diags[0].msg);
        let (clean, _) = dream_lower::lower_with(session.program(), &session, &loaded.sources, *opts);
        assert!(kept.to_string() == clean.to_string(), "{text}");
        shaders.made.load(Ordering::Relaxed)
    }

    #[test]
    fn a_shader_is_made_again_when_what_it_does_changed_and_only_then() {
        const TEXT: &str = include_str!("../tests/data/with_shaders.dream");
        let dir = std::env::temp_dir().join(format!("dream-shaders-{}", std::process::id()));
        std::fs::create_dir_all(&dir).unwrap();
        let shaders = Shaders::default();
        let opts = |target| dream_lower::Opts { target, ..Default::default() };
        let linux = opts(Target::X64_LINUX);
        assert_eq!(shaders_made(&dir.join("first.dream"), TEXT, &shaders, &linux), 4);
        assert_eq!(shaders_made(&dir.join("second.dream"), TEXT, &shaders, &linux), 0);
        let (kernel, others) = (TEXT.find("@shader.kernel(64)\nfn altered").unwrap(), TEXT.find("@shader.kernel(64)\nfn divided").unwrap());
        let moved = format!("{}{}{}", &TEXT[..kernel], &TEXT[others..], &TEXT[kernel..others]);
        let same = [
            moved,
            format!("// one line more\n{TEXT}"),
            TEXT.replace("changed(", "of_another_name("),
            TEXT.replace("altered", "zeta").replace("corners", "alpha"),
            TEXT.replace("Seen", "Shown").replace("shade(", "bright("),
            TEXT.replace("seven is refused", "no seven here"),
            TEXT.replace("var sum = of", "var sum = 1 + of"),
        ];
        for target in [Target::X64_LINUX, Target::X64_WINDOWS, Target::A64_MACOS] {
            assert_eq!(shaders_made(&dir.join("main.dream"), TEXT, &shaders, &opts(target)), if target == Target::X64_LINUX { 0 } else { 4 }, "{target}");
            for (k, text) in same.iter().enumerate() {
                assert!(text != TEXT, "{k}");
                assert_eq!(shaders_made(&dir.join("main.dream"), text, &shaders, &opts(target)), 0, "{target} {k}: {text}");
            }
        }
        let others = [
            ("STEP: u32 = 3", "STEP: u32 = 5", 1),
            ("+% by }", "-% by }", 1),
            ("x == 7", "x == 8", 1),
            ("x / (x -% 1)", "x % (x -% 1)", 1),
            ("@shader.kernel(64)\nfn divided", "@shader.kernel(32)\nfn divided", 1),
            ("x * 0.5", "x * 0.25", 2),
            ("corner.vertex == 1", "corner.vertex == 2", 1),
            ("shade: shade(x)", "shade: shade(wide)", 1),
            ("0.0, 0.0, 1.0] }\n\nfn told", "0.0, 1.0, 1.0] }\n\nfn told", 1),
        ];
        for (from, to, made) in others {
            let text = TEXT.replacen(from, to, 1);
            assert!(text != TEXT, "{from}");
            assert_eq!(shaders_made(&dir.join("main.dream"), &text, &shaders, &linux), made, "{to}");
            assert_eq!(shaders_made(&dir.join("main.dream"), &text, &shaders, &linux), 0, "{to}");
        }
        std::fs::remove_dir_all(&dir).unwrap();
    }
}
