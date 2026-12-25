use dream_a64::Reg;
use dream_a64::abi::{Assigner, Place};
use dream_ir::foreign::{Shape, agree};
use dream_ir::{Conv, Type};

fn record(size: u32, align: u32, align_of_parts: u32, scalars: &[(u32, Type)]) -> Shape {
    Shape { size, align, align_of_parts, is_record: true, has_gaps: false, stays_whole: false, narrow: None, scalars: scalars.to_vec(), fields: scalars.len() }
}
fn places(conv: Conv, args: &[Shape]) -> Vec<Place> {
    let sig = agree(conv, args, None, None).unwrap().sig;
    let mut a = Assigner::of(conv);
    sig.params.iter().map(|p| a.arg(p)).collect()
}

#[test]
fn an_aligned_record_on_the_stack_takes_no_register_from_what_follows() {
    let vector = record(16, 16, 16, &[(0, Type::F32.vec(4))]);
    let mut args = vec![Shape::scalar(Type::I32)];
    args.extend((0..8).map(|_| Shape::scalar(Type::F64)));
    args.extend([Shape::scalar(Type::F32), vector, Shape::scalar(Type::PTR)]);
    let at = places(Conv::Aapcs, &args);
    assert_eq!(at[9..], [Place::Stack(0), Place::Stack(16), Place::Stack(24), Place::Reg(Reg::X1)]);
}

#[test]
fn only_the_alignment_of_the_parts_of_a_record_counts() {
    let one = Shape::scalar(Type::I32);
    let of_two = |align_of_parts| [one.clone(), record(16, 16, align_of_parts, &[(0, Type::F32)])];
    assert_eq!(places(Conv::Aapcs, &of_two(4)), [Place::Reg(Reg::X0), Place::Reg(Reg::X1), Place::Reg(Reg::X2)]);
    assert_eq!(places(Conv::Aapcs, &of_two(16)), [Place::Reg(Reg::X0), Place::Reg(Reg::X2), Place::Reg(Reg::X3)]);
    let mut args = vec![Shape::scalar(Type::I64); 9];
    args.push(record(16, 16, 4, &[(0, Type::F32)]));
    assert_eq!(places(Conv::Aapcs, &args)[8..], [Place::Stack(0), Place::Stack(8), Place::Stack(16)]);
    args[9].align_of_parts = 16;
    assert_eq!(places(Conv::Aapcs, &args)[8..], [Place::Stack(0), Place::Stack(16), Place::Stack(24)]);
}
