unsafe extern "C" {
    fn mallopt(parameter: i32, value: i32) -> i32;
}

const M_TRIM_THRESHOLD: i32 = -1;
const M_TOP_PAD: i32 = -2;
const M_MMAP_THRESHOLD: i32 = -3;
const HEAP_GROWTH: i32 = 4 << 20;
const SEPARATELY_MAPPED: i32 = 16 << 20;

pub fn grow_heaps_in_large_steps() {
    unsafe {
        mallopt(M_TOP_PAD, HEAP_GROWTH);
        mallopt(M_TRIM_THRESHOLD, i32::MAX);
        mallopt(M_MMAP_THRESHOLD, SEPARATELY_MAPPED);
    }
}
