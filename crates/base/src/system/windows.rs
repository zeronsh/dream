use crate::located::Located;
use super::Facts;
use crate::image::Zone;
use std::alloc::{GlobalAlloc, Layout, System};
use std::ffi::{OsStr, OsString, c_void};
use std::fs::File;
use std::io::{Error, ErrorKind, Result};
use std::sync::LazyLock;
use std::sync::atomic::{AtomicU8, AtomicU32, AtomicUsize, Ordering};
use std::os::windows::ffi::{OsStrExt, OsStringExt};
use std::os::windows::fs::{FileExt, OpenOptionsExt};
use std::os::windows::io::AsRawHandle;
use std::path::{Path, PathBuf};
use std::ptr::{null, null_mut};

pub(crate) use super::compared::Original;

pub const PAGE: usize = 4096;
pub(crate) const MAPPED_IN: usize = 64 << 10;
pub(crate) const COMMITS: bool = true;
pub const FORKS: bool = false;
pub(crate) const FAULTS_IN_THE_LIBRARY: bool = false;

type Handle = *mut c_void;
type Bool = i32;

#[repr(C)]
#[derive(Default)]
struct BasicInfo {
    created: i64,
    accessed: i64,
    written: i64,
    changed: i64,
    attributes: u32,
}
#[repr(C)]
#[derive(Default)]
struct HandleInfo {
    attributes: u32,
    times: [[u32; 2]; 3],
    volume: u32,
    size: [u32; 2],
    links: u32,
    index: [u32; 2],
}
#[repr(C)]
#[derive(Default)]
struct Region {
    start: usize,
    of: usize,
    first_protection: u32,
    part: u16,
    len: usize,
    state: u32,
    protection: u32,
    kind: u32,
}
#[repr(C)]
#[derive(Default)]
struct Overlapped {
    state: [usize; 2],
    place: [u32; 2],
    event: usize,
}
#[repr(C)]
struct StartUp {
    size: u32,
    texts: [*mut u16; 3],
    numbers: [u32; 8],
    show: u16,
    reserved: u16,
    more: *mut u8,
    streams: [Handle; 3],
}
#[repr(C)]
struct Started {
    process: Handle,
    thread: Handle,
    ids: [u32; 2],
}

#[link(name = "kernel32")]
unsafe extern "system" {
    fn VirtualAlloc(at: *mut c_void, len: usize, kind: u32, protection: u32) -> *mut c_void;
    fn CreateFileMappingW(file: Handle, security: *const c_void, protection: u32, high: u32, low: u32, name: *const u16) -> Handle;
    fn MapViewOfFileEx(mapping: Handle, access: u32, high: u32, low: u32, len: usize, at: *mut c_void) -> *mut c_void;
    fn VirtualFree(at: *mut c_void, len: usize, kind: u32) -> Bool;
    fn VirtualQuery(at: *const c_void, into: *mut Region, len: usize) -> usize;
    fn VirtualProtect(at: *mut c_void, len: usize, protection: u32, before: *mut u32) -> Bool;
    fn AddVectoredExceptionHandler(first: u32, handler: unsafe extern "system" fn(*const *const Exception) -> i32) -> Handle;
    fn UnmapViewOfFile(at: *const c_void) -> Bool;
    fn CloseHandle(handle: Handle) -> Bool;
    fn PrefetchVirtualMemory(process: Handle, count: usize, ranges: *const [usize; 2], flags: u32) -> Bool;
    fn GetCurrentProcess() -> Handle;
    fn SetPriorityClass(process: Handle, class: u32) -> Bool;
    fn GetModuleHandleW(name: *const u16) -> *const u8;
    fn GetSystemDirectoryW(into: *mut u16, len: u32) -> u32;
    fn GetFileInformationByHandle(file: Handle, into: *mut HandleInfo) -> Bool;
    fn GetFileInformationByHandleEx(file: Handle, class: i32, into: *mut c_void, len: u32) -> Bool;
    fn GetFileType(file: Handle) -> u32;
    fn LockFileEx(file: Handle, how: u32, reserved: u32, low: u32, high: u32, place: *mut Overlapped) -> Bool;
    fn SetHandleInformation(handle: Handle, what: u32, flags: u32) -> Bool;
    fn GetCommandLineW() -> *const u16;
    fn CreateProcessW(program: *const u16, line: *mut u16, process: *const c_void, thread: *const c_void, inherits: Bool, flags: u32, environment: *const c_void, folder: *const u16, how: *const StartUp, into: *mut Started) -> Bool;
    fn InitializeProcThreadAttributeList(list: *mut usize, count: u32, flags: u32, size: *mut usize) -> Bool;
    fn UpdateProcThreadAttribute(list: *mut usize, flags: u32, what: usize, value: *const Handle, size: usize, before: *mut c_void, len: *mut usize) -> Bool;
    fn GetStdHandle(which: u32) -> Handle;
    fn WaitForSingleObject(object: Handle, millis: u32) -> u32;
    fn GetExitCodeProcess(process: Handle, code: *mut u32) -> Bool;
    fn TerminateProcess(process: Handle, code: u32) -> Bool;
    fn CreateToolhelp32Snapshot(what: u32, process: u32) -> Handle;
    fn Thread32First(snapshot: Handle, into: *mut ThreadOfSystem) -> Bool;
    fn Thread32Next(snapshot: Handle, into: *mut ThreadOfSystem) -> Bool;
    fn OpenThread(access: u32, inherits: Bool, id: u32) -> Handle;
    fn SuspendThread(thread: Handle) -> u32;
    fn ResumeThread(thread: Handle) -> u32;
    fn GetCurrentThreadId() -> u32;
    fn GetCurrentProcessId() -> u32;
    fn Sleep(millis: u32);
    fn ConvertThreadToFiber(given: *mut c_void) -> Handle;
    fn ConvertFiberToThread() -> Bool;
    fn CreateFiberEx(commit: usize, reserve: usize, flags: u32, run: unsafe extern "system" fn(*mut c_void), given: *mut c_void) -> Handle;
    fn SwitchToFiber(fiber: Handle);
    fn DeleteFiber(fiber: Handle);
}
#[link(name = "ntdll")]
unsafe extern "system" {
    fn NtQueryVolumeInformationFile(file: Handle, status: *mut [usize; 2], into: *mut [u64; 3], len: u32, class: u32) -> i32;
}

#[repr(C)]
struct Exception {
    code: u32,
    flags: u32,
    earlier: *const Exception,
    at: usize,
    count: u32,
    facts: [usize; 15],
}

const NOT_A_FILE: Handle = -1isize as Handle;
const NO_ACCESS: u32 = 1;
const COMMIT: u32 = 0x1000;
const RESERVE: u32 = 0x2000;
const RELEASE: u32 = 0x8000;
const READ_WRITE: u32 = 4;
const READ_ONLY: u32 = 2;
const COPY_WHEN_WRITTEN: u32 = 8;
const VIEW_TO_COPY: u32 = 1;
const VIEW_TO_READ: u32 = 4;
const FOREVER: u32 = u32::MAX;

fn check(result: Bool) -> Result<()> {
    if result == 0 { Err(Error::last_os_error()) } else { Ok(()) }
}

pub trait Positioned {
    fn read_exact_at(&self, into: &mut [u8], at: u64) -> Result<()>;
    fn read_at(&self, into: &mut [u8], at: u64) -> Result<usize>;
    fn write_at(&self, bytes: &[u8], at: u64) -> Result<usize>;
    fn write_all_at(&self, bytes: &[u8], at: u64) -> Result<()>;
}
impl Positioned for File {
    fn read_at(&self, into: &mut [u8], at: u64) -> Result<usize> {
        self.seek_read(into, at)
    }
    fn read_exact_at(&self, mut into: &mut [u8], mut at: u64) -> Result<()> {
        while !into.is_empty() {
            match self.seek_read(into, at) {
                Ok(0) => return Err(ErrorKind::UnexpectedEof.into()),
                Ok(n) => {
                    into = &mut into[n..];
                    at += n as u64;
                }
                Err(e) => return Err(e),
            }
        }
        Ok(())
    }
    fn write_at(&self, bytes: &[u8], at: u64) -> Result<usize> {
        self.seek_write(bytes, at)
    }
    fn write_all_at(&self, mut bytes: &[u8], mut at: u64) -> Result<()> {
        while !bytes.is_empty() {
            match self.seek_write(bytes, at)? {
                0 => return Err(ErrorKind::WriteZero.into()),
                n => {
                    bytes = &bytes[n..];
                    at += n as u64;
                }
            }
        }
        Ok(())
    }
}

pub(crate) fn map(at: usize, len: usize, file: Option<&File>) -> Result<()> {
    let got = match file {
        None => unsafe { VirtualAlloc(at as *mut c_void, len, RESERVE, READ_WRITE) },
        Some(file) => unsafe {
            let sparing = view(file, len, READ_ONLY, VIEW_TO_READ, at)?;
            if len <= STEPS * STEP && handle_faults() && open_to_write(at) {
                sparing
            } else {
                UnmapViewOfFile(sparing);
                view(file, len, COPY_WHEN_WRITTEN, VIEW_TO_COPY, at)?
            }
        },
    };
    if got as usize == at { Ok(()) } else { Err(Error::other("the address of the image is taken")) }
}
pub(crate) fn map_over(_: usize, _: usize) -> Result<()> {
    Ok(())
}
pub(crate) fn commit(at: usize, len: usize) -> bool {
    unsafe { !VirtualAlloc(at as *mut c_void, len, COMMIT, READ_WRITE).is_null() }
}

fn view(file: &File, len: usize, protection: u32, access: u32, at: usize) -> Result<*mut c_void> {
    unsafe {
        let mapping = CreateFileMappingW(file.as_raw_handle(), null(), protection, 0, 0, null());
        if mapping.is_null() {
            return Err(Error::last_os_error());
        }
        let start = MapViewOfFileEx(mapping, access, 0, 0, len, at as *mut c_void);
        let failure = Error::last_os_error();
        CloseHandle(mapping);
        if start.is_null() { Err(failure) } else { Ok(start) }
    }
}
pub(crate) fn map_shared(file: &File, len: usize, at_once: bool) -> Result<*const u8> {
    let start = view(file, len, READ_ONLY, VIEW_TO_READ, 0)?;
    if at_once {
        unsafe { PrefetchVirtualMemory(GetCurrentProcess(), 1, &[start as usize, len], 0) };
    }
    Ok(start.cast())
}
pub(crate) unsafe fn unmap_shared(start: *const u8, _: usize) {
    unsafe { UnmapViewOfFile(start.cast()) };
}

pub(crate) fn prefer_huge_pages(_: usize, _: usize) {}

pub(crate) fn fill(_: usize, _: usize) {}

pub fn share_one_heap() {}

pub fn grow_heaps_in_large_steps() {}

pub fn give_way() {
    const BELOW_NORMAL: u32 = 0x4000;
    unsafe { SetPriorityClass(GetCurrentProcess(), BELOW_NORMAL) };
}

fn be_the_one_that_ends_the_process() {
    const NOBODY: u32 = 0;
    static THE_ONE: AtomicU32 = AtomicU32::new(NOBODY);
    let me = unsafe { GetCurrentThreadId() };
    if THE_ONE.compare_exchange(NOBODY, me, Ordering::SeqCst, Ordering::SeqCst).is_err_and(|one| one != me) {
        loop {
            unsafe { Sleep(FOREVER) };
        }
    }
}

pub fn leave_at_once(status: i32) -> ! {
    be_the_one_that_ends_the_process();
    unsafe { TerminateProcess(GetCurrentProcess(), status as u32) };
    std::process::abort()
}

pub(crate) fn fork() -> i32 {
    -1
}
pub(crate) fn wait_for(_: i32) {}

pub fn own_executable() -> Result<PathBuf> {
    std::env::current_exe()
}

pub fn has_fixed_addresses() -> bool {
    const MAY_MOVE: u16 = 0x40;
    const HEADER_AT: usize = 0x3c;
    const CHARACTERISTICS: usize = 0x5e;
    unsafe {
        let start = GetModuleHandleW(null());
        let header = start.add(HEADER_AT).cast::<u32>().read() as usize;
        start.add(header + CHARACTERISTICS).cast::<u16>().read() & MAY_MOVE == 0
    }
}
pub fn start_again_at_fixed_addresses() {}
pub fn has_to_start_again() -> bool {
    false
}

pub(crate) fn boot() -> Vec<u8> {
    const NUMBER_OF_THIS_START: usize = 0x7ffe_02c4;
    unsafe { (NUMBER_OF_THIS_START as *const u32).read_volatile() }.to_le_bytes().to_vec()
}

pub(crate) fn free_space(file: &File) -> Result<u64> {
    const SIZES: u32 = 3;
    let mut found = [0u64; 3];
    let result = unsafe { NtQueryVolumeInformationFile(file.as_raw_handle(), &mut [0; 2], &mut found, size_of_val(&found) as u32, SIZES) };
    if result < 0 {
        return Err(Error::other("the size of the disk is not known"));
    }
    let [_, free, unit] = found;
    Ok(free.saturating_mul((unit & 0xffff_ffff) * (unit >> 32)))
}

const STEP: usize = 1 << 16;
const STEPS: usize = (4 << 30) / STEP;
const CLOSED: u8 = 0;
const OPENING: u8 = 1;
const OPEN: u8 = 2;
static STATE_OF_STEP: [AtomicU8; STEPS] = [const { AtomicU8::new(CLOSED) }; STEPS];

fn is_writable(at: usize) -> bool {
    let mut found = Region::default();
    let known = unsafe { VirtualQuery(at as *const c_void, &mut found, size_of::<Region>()) } != 0;
    known && matches!(found.protection, READ_WRITE | COPY_WHEN_WRITTEN)
}
fn open_to_write(at: usize) -> bool {
    let step = at.wrapping_sub(Zone::Library.start()) / STEP;
    let Some(state) = STATE_OF_STEP.get(step) else { return false };
    match state.compare_exchange(CLOSED, OPENING, Ordering::Acquire, Ordering::Acquire) {
        Ok(_) => {
            let is_done = protect(Zone::Library.start() + step * STEP, STEP, COPY_WHEN_WRITTEN);
            state.store(OPEN, Ordering::Release);
            is_done
        }
        Err(OPENING) => true,
        Err(_) => is_writable(at),
    }
}

const PART: usize = 1 << 20;
const PLACES: usize = 512;
struct Reserved {
    start: AtomicUsize,
    end: AtomicUsize,
}
static ALL_RESERVED: AtomicUsize = AtomicUsize::new(0);
static RESERVED: [Reserved; PLACES] = [const { Reserved { start: AtomicUsize::new(0), end: AtomicUsize::new(0) } }; PLACES];

pub(crate) unsafe fn zeroed_when_touched(layout: Layout) -> *mut u8 {
    const IS_TAKEN: usize = 1;
    static IS_COMMITTED_WHEN_TOUCHED: LazyLock<bool> = LazyLock::new(handle_faults);
    let is_large = layout.size() >= PART && *IS_COMMITTED_WHEN_TOUCHED;
    let place = if is_large { RESERVED.iter().find(|r| r.start.compare_exchange(0, IS_TAKEN, Ordering::Relaxed, Ordering::Relaxed).is_ok()) } else { None };
    let Some(place) = place else { return unsafe { System.alloc_zeroed(layout) } };
    ALL_RESERVED.fetch_add(1, Ordering::Relaxed);
    let start = unsafe { VirtualAlloc(null_mut(), layout.size(), RESERVE, READ_WRITE) };
    place.start.store(start as usize, Ordering::Relaxed);
    if start.is_null() {
        ALL_RESERVED.fetch_sub(1, Ordering::Relaxed);
    } else {
        place.end.store(start as usize + layout.size(), Ordering::Release);
    }
    start.cast()
}
fn reserved(start: *mut u8) -> Option<&'static Reserved> {
    if ALL_RESERVED.load(Ordering::Relaxed) == 0 {
        return None;
    }
    RESERVED.iter().find(|r| r.start.load(Ordering::Relaxed) == start as usize)
}
pub(crate) unsafe fn give_back(start: *mut u8, layout: Layout) {
    let Some(place) = reserved(start) else { return unsafe { System.dealloc(start, layout) } };
    place.end.store(0, Ordering::Relaxed);
    unsafe { VirtualFree(start.cast(), 0, RELEASE) };
    place.start.store(0, Ordering::Release);
    ALL_RESERVED.fetch_sub(1, Ordering::Relaxed);
}
pub(crate) unsafe fn resize(start: *mut u8, layout: Layout, size: usize) -> *mut u8 {
    if reserved(start).is_none() {
        return unsafe { System.realloc(start, layout, size) };
    }
    unsafe {
        let to = System.alloc(Layout::from_size_align_unchecked(size, layout.align()));
        if !to.is_null() {
            to.copy_from_nonoverlapping(start, size.min(layout.size()));
            give_back(start, layout);
        }
        to
    }
}
fn commit_touched(at: usize) -> bool {
    let holds = |r: &&Reserved| at < r.end.load(Ordering::Acquire) && at >= r.start.load(Ordering::Relaxed);
    let Some(place) = RESERVED.iter().find(holds) else { return false };
    let from = place.start.load(Ordering::Relaxed).max(at & !(PART - 1));
    let to = place.end.load(Ordering::Relaxed).min((at | (PART - 1)) + 1);
    if !commit(from, to - from) {
        std::alloc::handle_alloc_error(Layout::from_size_align(to - from, PAGE).unwrap());
    }
    true
}

unsafe extern "system" fn on_exception(what: *const *const Exception) -> i32 {
    const NOT_ALLOWED: u32 = 0xc000_0005;
    const TRY_AGAIN: i32 = -1;
    const NOT_OURS: i32 = 0;
    let e = unsafe { &**what };
    const TO_WRITE: usize = 1;
    let is_handled = e.code == NOT_ALLOWED && (e.facts[0] == TO_WRITE && open_to_write(e.facts[1]) || crate::kept::on_fault(e.facts[1]) || crate::kept::on_forbidden(e.facts[1]) || e.facts[0] <= TO_WRITE && commit_touched(e.facts[1]));
    if is_handled { TRY_AGAIN } else { NOT_OURS }
}
fn handle_faults() -> bool {
    const BEFORE_ALL_OTHERS: u32 = 1;
    unsafe { !AddVectoredExceptionHandler(BEFORE_ALL_OTHERS, on_exception).is_null() }
}
fn protect(start: usize, len: usize, how: u32) -> bool {
    unsafe { VirtualProtect(start as *mut c_void, len, how, &mut 0) != 0 }
}

pub(crate) fn watch(regions: &[(usize, usize)]) -> bool {
    handle_faults() && regions.iter().all(|r| protect(r.0, r.1, NO_ACCESS))
}
pub(crate) fn allow(start: usize, len: usize) -> bool {
    protect(start, len, if Zone::of(start as *const u8) == Zone::Library { COPY_WHEN_WRITTEN } else { READ_WRITE })
}

pub(crate) struct Faults {
    start: usize,
    len: usize,
    writable: usize,
}
impl Faults {
    pub fn within(regions: &[(usize, usize)]) -> Option<Faults> {
        const VIEW_TO_WRITE: u32 = 2;
        let (start, len) = regions[0];
        unsafe {
            let section = CreateFileMappingW(NOT_A_FILE, null(), READ_WRITE, (len >> 32) as u32, len as u32, null());
            if section.is_null() {
                return None;
            }
            let writable = MapViewOfFileEx(section, VIEW_TO_WRITE, 0, 0, len, null_mut()) as usize;
            let is_mapped = writable != 0 && VirtualFree(start as *mut c_void, 0, RELEASE) != 0 && MapViewOfFileEx(section, VIEW_TO_WRITE, 0, 0, len, start as *mut c_void) as usize == start;
            CloseHandle(section);
            (is_mapped && protect(start, len, NO_ACCESS) && handle_faults()).then_some(Faults { start, len, writable })
        }
    }
    pub fn fill(&self, at: *mut u8, bytes: &[u8]) -> bool {
        let offset = (at as usize).wrapping_sub(self.start);
        let is_watched = offset < self.len;
        let to = if is_watched { (self.writable + offset) as *mut u8 } else { at };
        unsafe { to.copy_from_nonoverlapping(bytes.as_ptr(), bytes.len()) };
        !is_watched || protect(at as usize, bytes.len(), READ_WRITE)
    }
    pub fn hand_down(_: &[(usize, usize)]) -> bool {
        true
    }
}

pub fn is_own(_: &File) -> bool {
    true
}
pub fn make_own_folder(path: &Path) -> Result<()> {
    std::fs::create_dir_all(path)
}
pub fn own_files() -> std::fs::OpenOptions {
    File::options()
}
pub fn new_own_file(path: &Path) -> Result<File> {
    File::create(path)
}
pub fn lock_for_writers(file: &File) -> Result<()> {
    const EXCLUSIVE: u32 = 2;
    const NO_FILE_REACHES: u32 = 1 << 30;
    let mut place = Overlapped { place: [0, NO_FILE_REACHES], ..Overlapped::default() };
    check(unsafe { LockFileEx(file.as_raw_handle(), EXCLUSIVE, 0, 1, 0, &mut place) })
}

impl Facts {
    pub fn of(path: &Path) -> Result<Facts> {
        const ONLY_FACTS: u32 = 0x80;
        const FOLDERS_TOO: u32 = 0x0200_0000;
        Facts::of_file(&File::options().access_mode(ONLY_FACTS).custom_flags(FOLDERS_TOO).open(path.located())?)
    }
    pub fn of_file(file: &File) -> Result<Facts> {
        const A_FOLDER: u32 = 0x10;
        const A_DEVICE: u32 = 0x40;
        const CHARACTERS: u32 = 2;
        const BASIC: i32 = 0;
        const FROM_1601_TO_1970: i64 = 11_644_473_600;
        const PER_SECOND: i64 = 10_000_000;
        let (mut all, mut basic) = (HandleInfo::default(), BasicInfo::default());
        unsafe {
            if GetFileType(file.as_raw_handle()) == CHARACTERS {
                return Ok(Facts { is_file: false, is_folder: false, device: 0, inode: 0, links: 1, size: 0, modified: (0, 0), changed: (0, 0) });
            }
            check(GetFileInformationByHandle(file.as_raw_handle(), &mut all))?;
            check(GetFileInformationByHandleEx(file.as_raw_handle(), BASIC, (&raw mut basic).cast(), size_of::<BasicInfo>() as u32))?;
        }
        let time = |t: i64| (t.div_euclid(PER_SECOND) - FROM_1601_TO_1970, t.rem_euclid(PER_SECOND) * 100);
        let long = |[high, low]: [u32; 2]| (high as u64) << 32 | low as u64;
        let is_folder = all.attributes & A_FOLDER != 0;
        Ok(Facts {
            is_file: !is_folder && all.attributes & A_DEVICE == 0,
            is_folder,
            device: all.volume as u64,
            inode: long(all.index),
            links: all.links as u64,
            size: long(all.size),
            modified: time(basic.written),
            changed: time(basic.changed),
        })
    }
}

pub fn open_plain(path: &Path) -> Result<File> {
    File::open(path.located())
}

pub fn wide(text: &OsStr) -> Vec<u16> {
    text.encode_wide().chain([0]).collect()
}

#[repr(C)]
struct ThreadOfSystem {
    size: u32,
    uses: u32,
    id: u32,
    process: u32,
    rest: [u32; 3],
}

unsafe fn stop_other_threads(snapshot: Handle) {
    const TO_SUSPEND: u32 = 2;
    let mut t = ThreadOfSystem { size: size_of::<ThreadOfSystem>() as u32, uses: 0, id: 0, process: 0, rest: [0; 3] };
    unsafe {
        let (me, ours) = (GetCurrentThreadId(), GetCurrentProcessId());
        let mut more = Thread32First(snapshot, &mut t);
        while more != 0 {
            if t.process == ours && t.id != me {
                SuspendThread(OpenThread(TO_SUSPEND, 0, t.id));
            }
            more = Thread32Next(snapshot, &mut t);
        }
    }
}

const ENVIRONMENT_IS_WIDE: u32 = 0x400;
const GIVEN_STREAMS: u32 = 0x100;
const IS_INHERITED: u32 = 1;

fn environment(told: &[(&str, impl AsRef<OsStr>)], without: &str) -> Vec<u16> {
    let kept = std::env::vars_os().filter(|v| v.0 != without && told.iter().all(|t| v.0 != t.0));
    let all = kept.chain(told.iter().map(|(name, value)| (name.into(), value.as_ref().to_owned())));
    all.flat_map(|(name, value)| name.encode_wide().chain([b'=' as u16]).chain(value.encode_wide()).chain([0]).collect::<Vec<_>>()).chain([0]).collect()
}

fn own_line() -> Vec<u16> {
    unsafe {
        let line = GetCommandLineW();
        let len = (0..).take_while(|i| *line.add(*i) != 0).count();
        std::slice::from_raw_parts(line, len + 1).to_vec()
    }
}

#[repr(C)]
struct StartUpWithHandles {
    how: StartUp,
    handles: *mut usize,
}

pub fn start_apart(program: &Path, args: Option<&[&str]>, told: &[(&str, &OsStr)], without: &str, input: File) -> Result<()> {
    const DETACHED: u32 = 8;
    const NEW_GROUP: u32 = 0x200;
    const HAS_HANDLES: u32 = 0x8_0000;
    const HANDLES_THAT_ARE_INHERITED: usize = 0x2_0002;
    let nowhere = File::options().read(true).write(true).open("NUL")?;
    let handles = [input.as_raw_handle(), nowhere.as_raw_handle()];
    let mut line = args.map_or_else(own_line, |args| wide(format!("dream {}", args.join(" ")).as_ref()));
    let folder = wide(program.parent().unwrap_or(program).as_os_str());
    let streams = [handles[0], handles[1], handles[1]];
    let mut len = 0;
    unsafe {
        InitializeProcThreadAttributeList(null_mut(), 1, 0, &mut len);
        let mut list = vec![0usize; len.div_ceil(size_of::<usize>())];
        check(InitializeProcThreadAttributeList(list.as_mut_ptr(), 1, 0, &mut len))?;
        check(UpdateProcThreadAttribute(list.as_mut_ptr(), 0, HANDLES_THAT_ARE_INHERITED, handles.as_ptr(), size_of_val(&handles), null_mut(), null_mut()))?;
        for handle in handles {
            check(SetHandleInformation(handle, IS_INHERITED, IS_INHERITED))?;
        }
        let how = StartUp { size: size_of::<StartUpWithHandles>() as u32, texts: [null_mut(); 3], numbers: [0, 0, 0, 0, 0, 0, 0, GIVEN_STREAMS], show: 0, reserved: 0, more: null_mut(), streams };
        let how = StartUpWithHandles { how, handles: list.as_mut_ptr() };
        let mut started = Started { process: null_mut(), thread: null_mut(), ids: [0; 2] };
        let flags = ENVIRONMENT_IS_WIDE | HAS_HANDLES | DETACHED | NEW_GROUP;
        check(CreateProcessW(wide(program.as_os_str()).as_ptr(), line.as_mut_ptr(), null(), null(), 1, flags, environment(told, without).as_ptr().cast(), folder.as_ptr(), (&raw const how).cast(), &mut started))?;
        CloseHandle(started.thread);
        CloseHandle(started.process);
    }
    Ok(())
}

pub struct Restart {
    program: Vec<u16>,
    environment: Vec<u16>,
}

impl Restart {
    pub fn new(program: &Path, _: impl Iterator<Item = OsString>, told: &[(&str, String)]) -> Option<Restart> {
        Some(Restart { program: wide(program.as_os_str()), environment: environment(told, "") })
    }
    pub fn now(&self) -> ! {
        const NOT_YET: u32 = 4;
        const THREADS: u32 = 4;
        be_the_one_that_ends_the_process();
        const STREAMS: [u32; 3] = [-10i32 as u32, -11i32 as u32, -12i32 as u32];
        let mut line = own_line();
        unsafe {
            STREAMS.iter().for_each(|s| _ = SetHandleInformation(GetStdHandle(*s), IS_INHERITED, IS_INHERITED));
            let how = StartUp { size: size_of::<StartUp>() as u32, texts: [null_mut(); 3], numbers: [0, 0, 0, 0, 0, 0, 0, GIVEN_STREAMS], show: 0, reserved: 0, more: null_mut(), streams: STREAMS.map(|s| GetStdHandle(s)) };
            let mut started = Started { process: null_mut(), thread: null_mut(), ids: [0; 2] };
            let mut status = 101;
            if CreateProcessW(self.program.as_ptr(), line.as_mut_ptr(), null(), null(), 1, ENVIRONMENT_IS_WIDE | NOT_YET, self.environment.as_ptr().cast(), null(), &how, &mut started) != 0 {
                stop_other_threads(CreateToolhelp32Snapshot(THREADS, 0));
                ResumeThread(started.thread);
                WaitForSingleObject(started.process, FOREVER);
                GetExitCodeProcess(started.process, &mut status);
            }
            leave_at_once(status as i32)
        }
    }
}

pub fn folder_of_libraries() -> Option<PathBuf> {
    let mut name = [0; 300];
    let len = unsafe { GetSystemDirectoryW(name.as_mut_ptr(), name.len() as u32) } as usize;
    name.get(..len).filter(|n| !n.is_empty()).map(|n| PathBuf::from(OsString::from_wide(n)))
}

pub fn whole(path: &Path) -> Result<PathBuf> {
    const AS_IT_IS: &str = "//?/";
    const OF_A_SERVER: &str = "//?/UNC/";
    let whole = shown(&path.located().canonicalize()?);
    let Some(text) = whole.to_str() else { return Ok(whole) };
    Ok(match (text.strip_prefix(OF_A_SERVER), text.strip_prefix(AS_IT_IS)) {
        (Some(rest), _) => PathBuf::from(format!("//{rest}")),
        (_, Some(rest)) => PathBuf::from(rest),
        _ => whole,
    })
}
pub fn to_start(program: PathBuf) -> PathBuf {
    const LONGEST_USUAL: usize = 240;
    let full = std::path::absolute(&program);
    if full.is_ok_and(|f| f.as_os_str().encode_wide().count() > LONGEST_USUAL) { program.canonicalize().unwrap_or(program) } else { program }
}
pub fn shown(path: &Path) -> PathBuf {
    match path.to_str() {
        Some(text) => PathBuf::from(text.replace('\\', "/")),
        None => path.to_owned(),
    }
}

thread_local!(static FIBER: std::cell::Cell<Handle> = const { std::cell::Cell::new(null_mut()) });

struct OnAStack<'a> {
    work: &'a mut dyn FnMut(),
    back: Handle,
}

unsafe extern "system" fn run_on_a_stack(given: *mut c_void) {
    unsafe {
        let given = given.cast::<OnAStack>();
        ((*given).work)();
        SwitchToFiber((*given).back);
    }
}

pub(crate) fn on_a_stack(size: usize, work: &mut dyn FnMut()) -> bool {
    const COMMITTED: usize = 64 << 10;
    const KEEPS_THE_FLOATS: u32 = 1;
    unsafe {
        let before = FIBER.get();
        let back = if before.is_null() { ConvertThreadToFiber(null_mut()) } else { before };
        if back.is_null() {
            return false;
        }
        let mut given = OnAStack { work, back };
        let fiber = CreateFiberEx(COMMITTED, size, KEEPS_THE_FLOATS, run_on_a_stack, (&raw mut given).cast());
        if !fiber.is_null() {
            FIBER.set(fiber);
            SwitchToFiber(fiber);
            FIBER.set(before);
            DeleteFiber(fiber);
        }
        if before.is_null() {
            ConvertFiberToThread();
        }
        !fiber.is_null()
    }
}
