use dream_base::Symbol;

macro_rules! words {
    ($($name:ident)*) => {
        pub use dream_base::sym::{$($name),*};
        pub const ALL: &[Symbol] = &[$($name),*];
    };
}
words! { LINEAR LAW TEST BY EXPECT ANY SHARED ONCE STATIC BECOME VIEW COMES_FROM FOREIGN UNION OUT_WORD WHEN LIKE ASM }
