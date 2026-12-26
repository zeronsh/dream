#![cfg(target_os = "linux")]

#[path = "../../dream/tests/common/skipped.rs"]
mod told;

use dream_ir::{InterruptAnswer, FuncId, PrivilegedOp};
use dream_x64::{Asm, L, Reg, RegSet, interrupt};
use std::process::Command;

fn disassemble(name: &str, bytes: &[u8]) -> Option<Vec<String>> {
    let path = std::env::temp_dir().join(format!("dream-x64-interrupt-{name}-{}", std::process::id()));
    std::fs::write(&path, bytes).unwrap();
    let out = Command::new("objdump").args(["-D", "-b", "binary", "-m", "i386:x86-64", "-M", "intel", "--no-show-raw-insn"]).arg(&path).output();
    std::fs::remove_file(&path).unwrap();
    let Ok(out) = out else {
        told::skipped("the reading of instructions of the machine", "this system has no objdump");
        return None;
    };
    let text = String::from_utf8(out.stdout).unwrap();
    Some(text.lines().filter_map(|l| l.split_once(":\t")).map(|(_, i)| i.split_whitespace().collect::<Vec<_>>().join(" ")).filter(|i| i != "nop" && !i.starts_with("nop ")).collect())
}

#[test]
fn instructions_of_the_machine() {
    use PrivilegedOp::*;
    let cases: [(PrivilegedOp, u32, &str); 20] = [
        (In8, 0, "in al,dx;movzx eax,al"),
        (In16, 0, "in ax,dx;movzx eax,ax"),
        (In32, 0, "in eax,dx"),
        (Out8, 0, "mov eax,ecx;out dx,al"),
        (Out16, 0, "mov eax,ecx;out dx,ax"),
        (Out32, 0, "mov eax,ecx;out dx,eax"),
        (ReadControl, 3, "mov rax,cr3"),
        (WriteControl, 4, "mov cr4,rdx"),
        (ReadSpecific, 0, "mov ecx,edx;rdmsr;shl rdx,0x20;or rax,rdx"),
        (WriteSpecific, 0, "mov rax,rcx;mov ecx,edx;mov rdx,rax;shr rdx,0x20;wrmsr"),
        (LoadInterrupts, 0, "lidt [rdx]"),
        (LoadSegments, 0, "lgdt [rdx]"),
        (LoadTask, 0, "ltr edx"),
        (ForgetPage, 0, "invlpg BYTE PTR [rdx]"),
        (CpuId, 1, "mov eax,edx;mov rsi,rbx;cpuid;mov eax,ebx;mov rbx,rsi"),
        (Allow, 0, "sti"),
        (Forbid, 0, "cli"),
        (ReadFlags, 0, "pushf;pop rax"),
        (Halt, 0, "hlt"),
        (AllowAndHalt, 0, "sti;hlt"),
    ];
    for (op, n, want) in cases {
        let mut a = Asm::new();
        a.privileged(op, n);
        let Some(got) = disassemble(&op.to_string(), &a.buf) else { return };
        assert_eq!(got.join(";"), want, "{op}");
    }
}

#[test]
fn an_entry_restores_what_the_function_it_calls_changes() {
    let kept = |clobbers: &[Reg], gets_code, widest| disassemble("entry", &interrupt::entry(InterruptAnswer { target: FuncId(0), code: gets_code, line: None }, RegSet::of(clobbers).bits(), widest).bytes);
    let Some(small) = kept(&[Reg::RCX], false, L::Y) else { return };
    let block = "mov rax,QWORD PTR [rax+0x7c8]";
    assert_eq!(
        small,
        [
            "push rax", "push rcx", "push rdi", "mov rax,QWORD PTR fs:0x0", "push rax", block, "mov QWORD PTR fs:0x0,rax", "sub rsp,0x8", "lea rdi,[rsp+0x28]", small[9].as_str(),
            "add rsp,0x8", "pop rax", "mov QWORD PTR fs:0x0,rax", "pop rdi", "pop rcx", "pop rax", "iretq",
        ]
    );
    assert!(small[9].starts_with("call"));
    for (widest, registers, moves, named) in [(L::X, 16, "movups", "xmm"), (L::Y, 16, "vmovups", "ymm"), (L::Z, 32, "vmovups", "zmm")] {
        for gets_code in [false, true] {
            let all = kept(&(0..64).map(Reg).collect::<Vec<_>>(), gets_code, widest).unwrap();
            let count = |start: &str| all.iter().filter(|l| l.starts_with(start)).count();
            assert_eq!(count("push "), 10);
            assert_eq!(count("pop "), 10);
            assert_eq!(all.iter().filter(|l| l.starts_with(moves) && l.contains(named)).count(), 2 * registers);
            assert_eq!(count("kmovq") > 0, widest == L::Z);
            assert_eq!(all.iter().any(|l| l == "mov rsi,QWORD PTR [rdi-0x8]"), gets_code);
            assert_eq!(all.iter().any(|l| l == "lea rsp,[rsp+0x8]"), gets_code);
        }
    }
}

#[test]
fn an_entry_that_nobody_returns_from_keeps_nothing() {
    let block = "mov rax,QWORD PTR [rax+0x7c8]";
    for code in [false, true] {
        let Some(got) = disassemble(&format!("last-{code}"), &interrupt::entry(InterruptAnswer { target: FuncId(0), code, line: Some(14) }, u64::MAX, L::Z).bytes) else { return };
        let first = ["mov rax,QWORD PTR fs:0x0", block, "mov QWORD PTR fs:0x0,rax"];
        let then: &[&str] = if code { &["lea rdi,[rsp+0x8]", "mov rsi,QWORD PTR [rsp]", "mov edx,0xe"] } else { &["lea rdi,[rsp]", "mov esi,0xe", "sub rsp,0x8"] };
        assert_eq!(got[..6], [&first[..], then].concat());
        assert!(got[6].starts_with("call") && got[7] == "ud2" && got.len() == 8, "{got:?}");
    }
}
