#[cfg(test)]
mod tests {
    use crate::modules::{Loaded, Loader};
    use dream_base::par::par_for;
    use dream_thir::Program;
    use std::path::{Path, PathBuf};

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
            let (late, diags) = dream_lower::lower_with(&of_this(session.program()), &session, &sources, Default::default());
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
}
