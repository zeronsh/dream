#![no_std]
#![no_main]

use core::arch::asm;
use core::fmt::{self, Write};
use core::sync::atomic::{AtomicU32, Ordering};

const APIC: usize = 0xfee0_0000;
const TICKS: u32 = 100;

unsafe fn out8(port: u16, v: u8) {
    unsafe { asm!("out dx, al", in("dx") port, in("al") v) }
}

fn apic(at: usize) -> *mut u32 {
    (APIC + at) as *mut u32
}

struct Serial;

impl Write for Serial {
    fn write_str(&mut self, s: &str) -> fmt::Result {
        s.bytes().for_each(|b| unsafe { out8(0x3f8, b) });
        Ok(())
    }
}

#[repr(C)]
#[derive(Clone, Copy)]
struct Gate {
    low: u16,
    segment: u16,
    kind: u16,
    middle: u16,
    high: u32,
    none: u32,
}

#[repr(C, packed)]
struct Descriptor {
    limit: u16,
    base: *const Gate,
}

static mut GATES: [Gate; 256] = [Gate { low: 0, segment: 0, kind: 0, middle: 0, high: 0, none: 0 }; 256];
static SEEN: AtomicU32 = AtomicU32::new(0);

unsafe extern "C" {
    fn tick_entry();
}

#[unsafe(no_mangle)]
extern "C" fn tick() {
    SEEN.fetch_add(1, Ordering::Relaxed);
    unsafe {
        apic(0x380).write_volatile(10000);
        apic(0xb0).write_volatile(0);
    }
}

#[unsafe(no_mangle)]
extern "C" fn kernel() {
    let from = unsafe { core::arch::x86_64::_rdtsc() };
    let entry = tick_entry as *const () as usize;
    unsafe {
        let gates = &raw mut GATES as *mut Gate;
        gates.add(32).write(Gate { low: entry as u16, segment: 8, kind: 0x8e00, middle: (entry >> 16) as u16, high: (entry >> 32) as u32, none: 0 });
        let at = Descriptor { limit: 4095, base: gates };
        asm!("lidt [{}]", in(reg) &at);
        out8(0x21, 0xff);
        out8(0xa1, 0xff);
        for (at, v) in [(0x3e0, 11), (0x320, 32), (0xf0, 0x1ff), (0x380, 10000)] {
            apic(at).write_volatile(v);
        }
        while SEEN.load(Ordering::Relaxed) < TICKS {
            asm!("sti", "hlt", "cli");
        }
    }
    let _ = writeln!(Serial, "{} ticks, begun at {from}", SEEN.load(Ordering::Relaxed));
    unsafe { asm!("out dx, ax", in("dx") 0x604u16, in("ax") 0x2000u16) }
}

#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    let _ = writeln!(Serial, "{info}");
    loop {
        unsafe { asm!("cli", "hlt") }
    }
}
