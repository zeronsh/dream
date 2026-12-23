use dream_a64::{Asm, Reg};
use dream_obj::{Form, RelocTarget, Target};

#[test]
fn only_programs_that_c_can_call_into_remember_the_block_of_a_thread() {
    for (target, form) in [Target::A64_MACOS, Target::A64_IOS, Target::A64_LINUX].into_iter().flat_map(|t| [Form::Static, Form::Hosted, Form::Library].map(|f| (t, f))) {
        let mut a = Asm::new();
        a.set_target(target.with(form));
        a.set_thread_ptr(Reg::X3, Reg::X4);
        let asks = a.finish().relocs.iter().any(|r| r.target == RelocTarget::ThreadSlot);
        assert_eq!(asks, form != Form::Static, "{target} {form:?}");
    }
}
