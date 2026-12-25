#![cfg(any(target_os = "linux", target_os = "freebsd", target_os = "macos"))]

#[path = "common/foreign.rs"]
mod shared;

use dream_base::par::par_map;
use shared::{dream, folder, good, repository};
use std::process::Command;

const PROGRAMS: [&str; 14] = ["shaders", "gpu_lives", "gpu_pictures", "pictures_many", "gpu_of_another", "shader_math", "shader_bytes", "shader_counts", "shader_trouble", "shader_trouble_requires", "shader_trouble_vertex", "shader_trouble_fragment", "groups", "gpu_lists"];

#[test]
fn functions_run_on_a_card() {
    let validates = std::path::Path::new("/usr/share/vulkan/explicit_layer.d/VkLayer_khronos_validation.json").exists();
    par_map(PROGRAMS.len() * 2, 3, |i| {
        let (name, optimized) = (PROGRAMS[i % PROGRAMS.len()], i >= PROGRAMS.len());
        if cfg!(target_os = "macos") && optimized && ["shader_trouble_vertex", "shader_trouble_fragment"].contains(&name) {
            return println!("{name}: tells by Metal in debug builds only");
        }
        let dir = folder(&format!("card-{i}"), &repository().join("tests/foreign/linux"));
        let file = format!("{name}.dream");
        if cfg!(target_os = "macos") {
            let text = std::fs::read_to_string(dir.join(&file)).unwrap();
            std::fs::write(dir.join(&file), text.replace("gpu.vulkan", "gpu.metal")).unwrap();
        }
        let mode: &[&str] = if optimized { &["-O"] } else { &[] };
        good(dream(&dir, &[&["build", "--accept-assume"], mode, &[&file, "-o", "program"]].concat()), &file);
        let mut run = Command::new(dir.join("program"));
        run.current_dir(&dir);
        if validates {
            run.env("VK_INSTANCE_LAYERS", "VK_LAYER_KHRONOS_validation").env("VK_LAYER_ENABLES", "VK_VALIDATION_FEATURE_ENABLE_SYNCHRONIZATION_VALIDATION_EXT");
        }
        let o = run.output().unwrap();
        let said = String::from_utf8_lossy(&o.stdout).into_owned();
        if said.starts_with("skipped") {
            return println!("{name}: {said}");
        }
        assert_eq!(said, std::fs::read_to_string(dir.join(format!("{name}.expect"))).unwrap(), "{name}");
        let wrong = String::from_utf8_lossy(&o.stderr);
        match std::fs::read_to_string(dir.join(format!("{name}.panic"))) {
            Ok(panic) => assert!(!o.status.success() && wrong.lines().any(|l| l.contains(panic.trim())), "{name}: {wrong}"),
            Err(_) => assert!(o.status.success(), "{name}: {wrong}"),
        }
    });
}

#[test]
fn programs_for_a_card_compile_for_a_mac() {
    let dir = folder("card-of-a-mac", &repository().join("tests/foreign/linux"));
    par_map(PROGRAMS.len(), 3, |i| {
        let (file, on_mac) = (format!("{}.dream", PROGRAMS[i]), format!("{}_on_a_mac.dream", PROGRAMS[i]));
        let text = std::fs::read_to_string(dir.join(&file)).unwrap();
        std::fs::write(dir.join(&on_mac), text.replace("gpu.vulkan", "gpu.metal")).unwrap();
        good(dream(&dir, &["build", "--accept-assume", "--target=aarch64-macos", &on_mac, "-o", PROGRAMS[i]]), &on_mac);
    });
}

fn checked_by_microsoft(tool: &std::ffi::OsStr, program: &std::path::Path) -> usize {
    let bytes = std::fs::read(program).unwrap();
    let word = |at: usize| u32::from_le_bytes(bytes[at..at + 4].try_into().unwrap()) as usize;
    let starts = (0..bytes.len() - 32).filter(|at| bytes[*at..].starts_with(b"DXBC") && word(at + 20) == 1 && word(at + 24) <= bytes.len() - at);
    let shaders: Vec<&[u8]> = starts.map(|at| &bytes[at..at + word(at + 24)]).collect();
    for (k, shader) in shaders.iter().enumerate() {
        let file = program.with_extension(format!("{k}.dxil"));
        std::fs::write(&file, shader).unwrap();
        let o = Command::new(tool).arg(&file).output().unwrap();
        assert!(o.status.success(), "{}: {}{}", file.display(), String::from_utf8_lossy(&o.stdout), String::from_utf8_lossy(&o.stderr));
    }
    shaders.len()
}

#[test]
fn programs_for_a_card_compile_for_windows() {
    let dir = folder("card-of-windows", &repository().join("tests/foreign/linux"));
    par_map(PROGRAMS.len(), 3, |i| {
        let (file, there) = (format!("{}.dream", PROGRAMS[i]), format!("{}_on_windows.dream", PROGRAMS[i]));
        let text = std::fs::read_to_string(dir.join(&file)).unwrap();
        std::fs::write(dir.join(&there), text.replace("gpu.vulkan", "gpu.direct")).unwrap();
        let program = format!("{}.exe", PROGRAMS[i]);
        good(dream(&dir, &["build", "--accept-assume", "--target=x86_64-windows", &there, "-o", &program]), &there);
        if let Some(tool) = std::env::var_os("DREAM_DXV") {
            assert!(checked_by_microsoft(&tool, &dir.join(&program)) > 0, "{there} holds no shader");
        }
    });
}
