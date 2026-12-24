use crate::join::{all_enums, all_ids, all_structs};
use crate::*;
use dream_base::compact::{Compact, Reader, Writer};
use dream_base::{compact_cases, compact_fields, compact_kinds};

macro_rules! ids {
    ($($t:ident $arena:ident)*) => {$(
        impl Compact for $t {
            #[inline]
            fn put(&self, w: &mut Writer) {
                if self.is_none() {
                    return w.small(0);
                }
                let on = self.0.wrapping_sub(w.value) as i32 as i64;
                w.large((on << 1 ^ on >> 63) as u64 + 1);
                w.value = self.0;
            }
            #[inline]
            fn take(r: &mut Reader) -> $t {
                let n = match r.large() {
                    0 => return $t::NONE,
                    n => n - 1,
                };
                r.value = r.value.wrapping_add(((n >> 1) as i64 ^ -((n & 1) as i64)) as u32);
                $t(r.value)
            }
        }
    )*};
}
all_ids!(ids);
all_structs!(compact_fields);

macro_rules! enums {
    ($($t:ident { $($unit:ident)* } { $($tuple:ident($($x:ident),*))* } { $($record:ident { $($f:ident),* })* })*) => {$(
        impl Compact for $t {
            fn put(&self, w: &mut Writer) {
                #[repr(u8)]
                enum Case { $($unit,)* $($tuple,)* $($record,)* }
                match *self {
                    $($t::$unit => w.out.push(Case::$unit as u8),)*
                    $($t::$tuple($($x),*) => {
                        w.out.push(Case::$tuple as u8);
                        $($x.put(w);)*
                    })*
                    $($t::$record { $($f),* } => {
                        w.out.push(Case::$record as u8);
                        $($f.put(w);)*
                    })*
                }
            }
            fn take(r: &mut Reader) -> $t {
                #[allow(non_upper_case_globals)]
                mod case {
                    #[repr(u8)]
                    enum Case { $($unit,)* $($tuple,)* $($record,)* }
                    $(pub const $unit: u8 = Case::$unit as u8;)*
                    $(pub const $tuple: u8 = Case::$tuple as u8;)*
                    $(pub const $record: u8 = Case::$record as u8;)*
                }
                match r.byte() {
                    $(case::$unit => $t::$unit,)*
                    $(case::$tuple => {
                        $(let $x = Compact::take(r);)*
                        $t::$tuple($($x),*)
                    })*
                    $(case::$record => {
                        $(let $f = Compact::take(r);)*
                        $t::$record { $($f),* }
                    })*
                    n => unreachable!("{n} is no {}", stringify!($t)),
                }
            }
        }
    )*};
}
all_enums!(enums);

compact_fields! {
    Ident { sym, span }
}
compact_kinds! { UnOp BinOp }
compact_cases! {
    Mode { 0 Read 1 Mut 2 Move }
    FnTyKind { 0 Many 1 Once 2 Owned 3 Address }
    FnFlavor { 0 Normal 1 Comptime 2 Ghost 3 Macro }
    VariantShape { 0 Unit 1 Tuple 2 Record }
}
