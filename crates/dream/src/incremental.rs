#[cfg(test)]
mod tests {
    use crate::modules::{Loaded, Loader};
    use dream_base::par::par_for;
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

    fn load(file: &Path) -> Loaded {
        let mut loader = Loader::new(file.parent().unwrap(), None, Loaded::default());
        loader.load(&[(file.into(), "main".into())], &[]).unwrap();
        let Loaded { asts, sources, .. } = &mut loader.loaded;
        assert!(dream_expand::expand(asts, sources).is_empty());
        loader.loaded
    }

    #[test]
    fn checking_on_demand_lowers_to_the_same_program() {
        let programs = programs();
        par_for(programs.len(), 1, |i| {
            let loaded = load(&programs[i]);
            let (program, diags) = dream_sema::check(&loaded.asts, &loaded.sources, Default::default());
            assert!(diags.is_empty(), "{}", programs[i].display());
            let (eager, untested) = dream_lower::lower(&program, &loaded.sources, Default::default());
            let (session, _) = dream_sema::Session::new(&loaded.asts, &loaded.sources);
            let (late, diags) = dream_lower::lower_with(session.program(), &session, &loaded.sources, Default::default());
            assert!(diags.len() == untested.len() && diags.iter().all(|d| d.code == "E0900"), "{}", programs[i].display());
            assert!(eager.to_string() == late.to_string(), "{}", programs[i].display());
        });
    }
}
