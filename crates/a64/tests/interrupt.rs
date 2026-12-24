mod common;
use common::objdump;
use dream_a64::{Asm, Reg, RegSet, interrupt};
use dream_ir::{InterruptAnswer, FuncId, PrivilegedOp};

fn text(words: &[u32]) -> Option<Vec<String>> {
    let name = format!("interrupt-{:?}", std::thread::current().id());
    objdump(&name.replace(['(', ')'], ""), words)
}
#[test]
fn instructions_of_the_machine() {
    use PrivilegedOp::*;
    let cases: [(PrivilegedOp, u32, &str); 13] = [
        (ReadSystem, 0x4212, "mrs x0, currentel"),
        (WriteSystem, 0x4208, "msr sp_el0, x0"),
        (System, 0x1bd1, "dc cvac, x0"),
        (AllowOnArm, 2, "msr daifclr, #0x2"),
        (ForbidOnArm, 15, "msr daifset, #0xf"),
        (Wait, 0, "wfi"),
        (SyncData, 15, "dsb sy"),
        (SyncData, 11, "dsb ish"),
        (OrderData, 10, "dmb ishst"),
        (SyncInstructions, 0, "isb"),
        (CallHypervisor, 0, "hvc #0"),
        (CallMonitor, 0, "smc #0"),
        (ReadSystem, 0x5801, "mrs x0, ctr_el0"),
    ];
    for (op, n, want) in cases {
        let mut a = Asm::new();
        a.privileged(op, n);
        let Some(got) = text(&a.buf) else { return };
        assert_eq!(got.join(";").to_lowercase(), want, "{op} {n:#x}");
    }
}
#[test]
fn an_entry_restores_what_the_function_it_calls_changes() {
    let kept = |clobbers: &[Reg]| text(&interrupt::entry(InterruptAnswer { target: FuncId(0), code: false, line: None }, RegSet::of(clobbers).0).bytes.chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect::<Vec<_>>());
    let Some(small) = kept(&[Reg::X0, Reg::X5, Reg::v(2)]) else { return };
    assert_eq!(small.first().unwrap(), "stp x29, x30, [sp, #-0x10]!");
    assert_eq!(small.last().unwrap(), "eret");
    assert_eq!(small[small.len() - 2], "ldp x16, x17, [sp], #0x10");
    let all = kept(&(0..64).map(Reg).collect::<Vec<_>>()).unwrap();
    for l in [&small, &all] {
        let saved: Vec<String> = l.iter().filter(|l| l.starts_with("stp")).map(|l| l.replace("stp", "ldp").replace("[sp, #-0x10]!", "[sp], #0x10").replace("[sp, #-0x20]!", "[sp], #0x20")).collect();
        let restored: Vec<String> = l.iter().filter(|l| l.starts_with("ldp")).cloned().collect();
        assert_eq!(saved.iter().rev().cloned().collect::<Vec<_>>(), restored[..restored.len() - 1]);
    }
    assert_eq!(all.iter().filter(|l| l.starts_with("stp q")).count(), 16);
}
#[test]
fn an_entry_that_nobody_returns_from_keeps_nothing() {
    let code = interrupt::entry(InterruptAnswer { target: FuncId(0), code: false, line: Some(3) }, u64::MAX);
    let Some(got) = text(&code.bytes.chunks(4).map(|w| u32::from_le_bytes(w.try_into().unwrap())).collect::<Vec<_>>()) else { return };
    assert_eq!(got.len(), 7);
    assert_eq!(got[2], "stp x16, x17, [sp, #-0x10]!");
    assert_eq!((got[5].as_str(), got[6].split(' ').next().unwrap()), ("mov w1, #0x3", "bl"));
}
