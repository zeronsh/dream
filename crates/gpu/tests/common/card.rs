use std::cell::RefCell;
use std::io::{Read, Write};
use std::ffi::{CStr, CString, c_char, c_int, c_void};
use std::ptr::{null, null_mut};
use std::sync::Once;

type Handle = *mut c_void;
type Place = u64;

unsafe extern "C" {
    fn dlopen(name: *const c_char, flags: c_int) -> *mut c_void;
    fn dlsym(library: *mut c_void, name: *const c_char) -> *mut c_void;
}

const LAVAPIPE: &str = "/usr/share/vulkan/icd.d/lvp_icd.json";
const LAYER: &CStr = c"VK_LAYER_KHRONOS_validation";

static TOLD: Once = Once::new();

thread_local! {
    static SAID: RefCell<Vec<String>> = const { RefCell::new(vec![]) };
}

#[repr(C)]
struct Told {
    kind: u32,
    next: *const c_void,
    flags: u32,
    name: *const c_char,
    number: i32,
    message: *const c_char,
}
unsafe extern "C" fn hear(_: u32, _: u32, told: *const Told, _: *mut c_void) -> u32 {
    let text = unsafe { CStr::from_ptr((*told).message) }.to_string_lossy().into_owned();
    SAID.with(|s| s.borrow_mut().push(text));
    0
}

#[repr(C)]
struct Listener {
    kind: u32,
    next: *const c_void,
    flags: u32,
    severity: u32,
    about: u32,
    call: unsafe extern "C" fn(u32, u32, *const Told, *mut c_void) -> u32,
    user: *mut c_void,
}
#[repr(C)]
struct Application {
    kind: u32,
    next: *const c_void,
    name: *const c_char,
    version: u32,
    engine: *const c_char,
    engine_version: u32,
    api: u32,
}
#[repr(C)]
struct InstanceWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    application: *const Application,
    layers: u32,
    layer_names: *const *const c_char,
    extensions: u32,
    extension_names: *const *const c_char,
}
#[repr(C)]
struct QueueWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    family: u32,
    count: u32,
    priorities: *const f32,
}
#[repr(C)]
struct OrderWish {
    kind: u32,
    next: *const c_void,
    is_known: u32,
    whole_card: u32,
    chains: u32,
}
#[repr(C)]
struct DeviceWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    queues: u32,
    queue_wishes: *const QueueWish,
    layers: u32,
    layer_names: *const *const c_char,
    extensions: u32,
    extension_names: *const *const c_char,
    features: *const c_void,
}
#[repr(C)]
struct BufferWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    size: u64,
    usage: u32,
    sharing: u32,
    families: u32,
    family_list: *const u32,
}
#[repr(C)]
#[derive(Default)]
struct Needs {
    size: u64,
    align: u64,
    kinds: u32,
}
#[repr(C)]
struct MemoryWish {
    kind: u32,
    next: *const c_void,
    size: u64,
    index: u32,
}
#[repr(C)]
struct Binding {
    binding: u32,
    kind: u32,
    count: u32,
    stages: u32,
    samplers: *const c_void,
}
#[repr(C)]
struct SetShapeWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    count: u32,
    bindings: *const Binding,
}
#[repr(C)]
struct PushRange {
    stages: u32,
    offset: u32,
    size: u32,
}
#[repr(C)]
struct ShapeWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    sets: u32,
    set_shapes: *const Place,
    pushes: u32,
    push_ranges: *const PushRange,
}
#[repr(C)]
struct ShaderWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    size: usize,
    code: *const u32,
}
#[repr(C)]
struct StageWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    stage: u32,
    shader: Place,
    name: *const c_char,
    constants: *const c_void,
}
#[repr(C)]
struct PipelineWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    stage: StageWish,
    shape: Place,
    base: Place,
    base_index: i32,
}
#[repr(C)]
struct PoolSize {
    kind: u32,
    count: u32,
}
#[repr(C)]
struct PoolWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    most: u32,
    sizes: u32,
    size_list: *const PoolSize,
}
#[repr(C)]
struct SetWish {
    kind: u32,
    next: *const c_void,
    pool: Place,
    count: u32,
    shapes: *const Place,
}
#[repr(C)]
struct BufferPart {
    buffer: Place,
    offset: u64,
    range: u64,
}
#[repr(C)]
struct Written {
    kind: u32,
    next: *const c_void,
    set: Place,
    binding: u32,
    element: u32,
    count: u32,
    what: u32,
    images: *const c_void,
    buffers: *const BufferPart,
    views: *const c_void,
}
#[repr(C)]
struct CommandPoolWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    family: u32,
}
#[repr(C)]
struct CommandWish {
    kind: u32,
    next: *const c_void,
    pool: Place,
    level: u32,
    count: u32,
}
#[repr(C)]
struct BeginWish {
    kind: u32,
    next: *const c_void,
    flags: u32,
    inherited: *const c_void,
}
#[repr(C)]
struct Work {
    kind: u32,
    next: *const c_void,
    waits: u32,
    wait_list: *const Place,
    wait_stages: *const u32,
    commands: u32,
    command_list: *const Handle,
    signals: u32,
    signal_list: *const Place,
}

macro_rules! functions {
    ($($field:ident = $name:literal ( $($arg:ty),* ) $(-> $ret:ty)?;)*) => {
        struct Functions { $($field: unsafe extern "C" fn($($arg),*) $(-> $ret)?),* }
        impl Functions {
            fn load(find: &dyn Fn(&str) -> *mut c_void) -> Functions {
                unsafe { Functions { $($field: std::mem::transmute(find($name))),* } }
            }
        }
    };
}
functions! {
    queue = "vkGetDeviceQueue"(Handle, u32, u32, *mut Handle);
    buffer = "vkCreateBuffer"(Handle, *const BufferWish, *const c_void, *mut Place) -> i32;
    needs = "vkGetBufferMemoryRequirements"(Handle, Place, *mut Needs);
    memory = "vkAllocateMemory"(Handle, *const MemoryWish, *const c_void, *mut Place) -> i32;
    bind = "vkBindBufferMemory"(Handle, Place, Place, u64) -> i32;
    map = "vkMapMemory"(Handle, Place, u64, u64, u32, *mut *mut u8) -> i32;
    set_shape = "vkCreateDescriptorSetLayout"(Handle, *const SetShapeWish, *const c_void, *mut Place) -> i32;
    shape = "vkCreatePipelineLayout"(Handle, *const ShapeWish, *const c_void, *mut Place) -> i32;
    shader = "vkCreateShaderModule"(Handle, *const ShaderWish, *const c_void, *mut Place) -> i32;
    drop_shader = "vkDestroyShaderModule"(Handle, Place, *const c_void);
    pipeline = "vkCreateComputePipelines"(Handle, Place, u32, *const PipelineWish, *const c_void, *mut Place) -> i32;
    drop_pipeline = "vkDestroyPipeline"(Handle, Place, *const c_void);
    pool = "vkCreateDescriptorPool"(Handle, *const PoolWish, *const c_void, *mut Place) -> i32;
    set = "vkAllocateDescriptorSets"(Handle, *const SetWish, *mut Place) -> i32;
    write_sets = "vkUpdateDescriptorSets"(Handle, u32, *const Written, u32, *const c_void);
    command_pool = "vkCreateCommandPool"(Handle, *const CommandPoolWish, *const c_void, *mut Place) -> i32;
    commands = "vkAllocateCommandBuffers"(Handle, *const CommandWish, *mut Handle) -> i32;
    begin = "vkBeginCommandBuffer"(Handle, *const BeginWish) -> i32;
    end = "vkEndCommandBuffer"(Handle) -> i32;
    use_pipeline = "vkCmdBindPipeline"(Handle, u32, Place);
    use_sets = "vkCmdBindDescriptorSets"(Handle, u32, Place, u32, u32, *const Place, u32, *const u32);
    push = "vkCmdPushConstants"(Handle, Place, u32, u32, u32, *const u8);
    dispatch = "vkCmdDispatch"(Handle, u32, u32, u32);
    submit = "vkQueueSubmit"(Handle, u32, *const Work, Place) -> i32;
    wait = "vkQueueWaitIdle"(Handle) -> i32;
}

const PLACES: usize = 10;
const BEHIND: usize = 4096;
const LEFT_ALONE: u8 = 0xa5;
const ROOM: usize = 1 << 20;
const PUSHED: u32 = 144;
const SHADER_STAGES: u32 = 32;

struct Card {
    f: Functions,
    device: Handle,
    queue: Handle,
    command: Handle,
    shape: Place,
    set: Place,
    memory: [*mut u8; PLACES],
}

fn good(answer: i32, what: &str) -> Result<(), String> {
    if answer == 0 { Ok(()) } else { Err(format!("{what} answered {answer}")) }
}

impl Card {
    fn open() -> Option<Card> {
        if std::env::var_os("VK_ICD_FILENAMES").is_none() && std::path::Path::new(LAVAPIPE).exists() {
            unsafe { std::env::set_var("VK_ICD_FILENAMES", LAVAPIPE) };
        }
        unsafe {
            let library = dlopen(c"libvulkan.so.1".as_ptr(), 2);
            if library.is_null() {
                return None;
            }
            let find: unsafe extern "C" fn(Handle, *const c_char) -> *mut c_void = std::mem::transmute(dlsym(library, c"vkGetInstanceProcAddr".as_ptr()));
            let of = |instance: Handle, name: &str| find(instance, CString::new(name).unwrap().as_ptr());
            let is_newer = std::env::args().nth(1).is_some();
            let api = 1 << 22 | if is_newer { 3 } else { 2 } << 12;
            let application = Application { kind: 0, next: null(), name: c"test".as_ptr(), version: 1, engine: c"test".as_ptr(), engine_version: 1, api };
            let listener = Listener { kind: 1000128004, next: null(), flags: 0, severity: 0x1100, about: 7, call: hear, user: null_mut() };
            let create: unsafe extern "C" fn(*const InstanceWish, *const c_void, *mut Handle) -> i32 = std::mem::transmute(of(null_mut(), "vkCreateInstance"));
            let mut instance = null_mut();
            let layers = [LAYER.as_ptr()];
            let extensions = [c"VK_EXT_debug_utils".as_ptr()];
            let mut wish = InstanceWish { kind: 1, next: &raw const listener as _, flags: 0, application: &application, layers: 1, layer_names: layers.as_ptr(), extensions: 1, extension_names: extensions.as_ptr() };
            let listens = create(&wish, null(), &mut instance) == 0;
            if !listens {
                SAID.take();
                TOLD.call_once(|| _ = std::io::stderr().write_all(b"\nNOT CHECKED: what programs for the GPU ask of Vulkan: its validation layers are missing (the package vulkan-validationlayers brings them)\n"));
                (wish.next, wish.layers, wish.extensions) = (null(), 0, 0);
                if create(&wish, null(), &mut instance) != 0 {
                    return None;
                }
            } else {
                let listen: unsafe extern "C" fn(Handle, *const Listener, *const c_void, *mut Place) -> i32 = std::mem::transmute(of(instance, "vkCreateDebugUtilsMessengerEXT"));
                listen(instance, &listener, null(), &mut 0);
            }
            let list: unsafe extern "C" fn(Handle, *mut u32, *mut Handle) -> i32 = std::mem::transmute(of(instance, "vkEnumeratePhysicalDevices"));
            let (mut count, mut card) = (1, null_mut());
            if list(instance, &mut count, &mut card) < 0 || count == 0 {
                return None;
            }
            let priority = 1.0f32;
            let queue = QueueWish { kind: 2, next: null(), flags: 0, family: 0, count: 1, priorities: &priority };
            let ordered = OrderWish { kind: 1000211000, next: null(), is_known: 1, whole_card: 1, chains: 0 };
            let wish = DeviceWish { kind: 3, next: if is_newer { &raw const ordered as _ } else { null() }, flags: 0, queues: 1, queue_wishes: &queue, layers: 0, layer_names: null(), extensions: 0, extension_names: null(), features: null() };
            let create: unsafe extern "C" fn(Handle, *const DeviceWish, *const c_void, *mut Handle) -> i32 = std::mem::transmute(of(instance, "vkCreateDevice"));
            let mut device = null_mut();
            if create(card, &wish, null(), &mut device) != 0 {
                return None;
            }
            let f = Functions::load(&|name| of(instance, name));
            let mut queue = null_mut();
            (f.queue)(device, 0, 0, &mut queue);
            let mut pool = 0;
            (f.command_pool)(device, &CommandPoolWish { kind: 39, next: null(), flags: 2, family: 0 }, null(), &mut pool);
            let mut command = null_mut();
            (f.commands)(device, &CommandWish { kind: 40, next: null(), pool, level: 0, count: 1 }, &mut command);
            let bindings: Vec<Binding> = (0..PLACES as u32).map(|binding| Binding { binding, kind: 7, count: 1, stages: SHADER_STAGES, samplers: null() }).collect();
            let mut set_shape = 0;
            (f.set_shape)(device, &SetShapeWish { kind: 32, next: null(), flags: 0, count: PLACES as u32, bindings: bindings.as_ptr() }, null(), &mut set_shape);
            let range = PushRange { stages: SHADER_STAGES, offset: 0, size: PUSHED };
            let mut shape = 0;
            (f.shape)(device, &ShapeWish { kind: 30, next: null(), flags: 0, sets: 1, set_shapes: &set_shape, pushes: 1, push_ranges: &range }, null(), &mut shape);
            let size = PoolSize { kind: 7, count: PLACES as u32 };
            let mut pool = 0;
            (f.pool)(device, &PoolWish { kind: 33, next: null(), flags: 0, most: 1, sizes: 1, size_list: &size }, null(), &mut pool);
            let mut set = 0;
            (f.set)(device, &SetWish { kind: 34, next: null(), pool, count: 1, shapes: &set_shape }, &mut set);
            let mut memory = [null_mut(); PLACES];
            for (k, at) in memory.iter_mut().enumerate() {
                let mut buffer = 0;
                (f.buffer)(device, &BufferWish { kind: 12, next: null(), flags: 0, size: ROOM as u64, usage: 32, sharing: 0, families: 0, family_list: null() }, null(), &mut buffer);
                let mut needs = Needs::default();
                (f.needs)(device, buffer, &mut needs);
                let mut taken = 0;
                let index = (0..32).find(|index| needs.kinds >> index & 1 != 0 && (f.memory)(device, &MemoryWish { kind: 5, next: null(), size: needs.size, index: *index }, null(), &mut taken) == 0 && (f.map)(device, taken, 0, needs.size, 0, at) == 0);
                index?;
                (f.bind)(device, buffer, taken, 0);
                let part = BufferPart { buffer, offset: 0, range: u64::MAX };
                let written = Written { kind: 35, next: null(), set, binding: k as u32, element: 0, count: 1, what: 7, images: null(), buffers: &part, views: null() };
                (f.write_sets)(device, 1, &written, 0, null());
            }
            Some(Card { f, device, queue, command, shape, set, memory })
        }
    }

    fn run(&self, code: &[u32], name: &str, given: &[u8], groups: [u32; 3]) -> Result<(), String> {
        let f = &self.f;
        let name = CString::new(name).unwrap();
        unsafe {
            let mut shader = 0;
            good((f.shader)(self.device, &ShaderWish { kind: 16, next: null(), flags: 0, size: code.len() * 4, code: code.as_ptr() }, null(), &mut shader), "vkCreateShaderModule")?;
            let stage = StageWish { kind: 18, next: null(), flags: 0, stage: SHADER_STAGES, shader, name: name.as_ptr(), constants: null() };
            let mut pipeline = 0;
            good((f.pipeline)(self.device, 0, 1, &PipelineWish { kind: 29, next: null(), flags: 0, stage, shape: self.shape, base: 0, base_index: 0 }, null(), &mut pipeline), "vkCreateComputePipelines")?;
            (f.begin)(self.command, &BeginWish { kind: 42, next: null(), flags: 1, inherited: null() });
            (f.use_pipeline)(self.command, 1, pipeline);
            (f.use_sets)(self.command, 1, self.shape, 0, 1, &self.set, 0, null());
            let mut pushed = given.to_vec();
            pushed.resize(PUSHED as usize, 0);
            (f.push)(self.command, self.shape, SHADER_STAGES, 0, PUSHED, pushed.as_ptr());
            (f.dispatch)(self.command, groups[0], groups[1], groups[2]);
            (f.end)(self.command);
            let work = Work { kind: 4, next: null(), waits: 0, wait_list: null(), wait_stages: null(), commands: 1, command_list: &self.command, signals: 0, signal_list: null() };
            let answer = good((f.submit)(self.queue, 1, &work, 0), "vkQueueSubmit").and_then(|_| good((f.wait)(self.queue), "vkQueueWaitIdle"));
            (f.drop_pipeline)(self.device, pipeline, null());
            (f.drop_shader)(self.device, shader, null());
            answer?;
        }
        let said = SAID.take();
        if said.is_empty() { Ok(()) } else { Err(format!("the validation layers say {}", said.join("\n"))) }
    }
}

fn number(from: &mut impl Read) -> Option<u32> {
    let mut four = [0; 4];
    from.read_exact(&mut four).ok()?;
    Some(u32::from_le_bytes(four))
}
fn bytes(from: &mut impl Read, count: u32) -> Vec<u8> {
    let mut all = vec![0; count as usize];
    from.read_exact(&mut all).unwrap();
    all
}

fn main() {
    let (mut input, mut output) = (std::io::stdin().lock(), std::io::stdout().lock());
    let card = Card::open();
    output.write_all(&[card.is_some() as u8]).unwrap();
    output.flush().unwrap();
    let Some(card) = card else { return };
    while let Some(words) = number(&mut input) {
        let groups = [0; 3].map(|_| number(&mut input).unwrap());
        let sizes = [0; PLACES + 1].map(|_| number(&mut input).unwrap());
        let code: Vec<u32> = bytes(&mut input, words * 4).chunks(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect();
        let given = bytes(&mut input, sizes[0]);
        for (at, size) in card.memory.iter().zip(&sizes[1..]) {
            let all = bytes(&mut input, *size);
            unsafe { std::ptr::copy_nonoverlapping(all.as_ptr(), *at, all.len()) };
            unsafe { std::ptr::write_bytes(at.add(all.len()), LEFT_ALONE, BEHIND) };
        }
        let is_left = |(at, size): (&*mut u8, &u32)| unsafe { std::slice::from_raw_parts(at.add(*size as usize), BEHIND) }.iter().all(|b| *b == LEFT_ALONE);
        let inside = |()| card.memory.iter().zip(&sizes[1..]).position(|b| !is_left(b)).map_or(Ok(()), |n| Err(format!("writes behind the end of buffer {n}")));
        match card.run(&code, "main", &given, groups).and_then(inside) {
            Ok(()) => {
                output.write_all(&0u32.to_le_bytes()).unwrap();
                for (at, size) in card.memory.iter().zip(&sizes[1..]) {
                    output.write_all(unsafe { std::slice::from_raw_parts(*at, *size as usize) }).unwrap();
                }
            }
            Err(e) => {
                output.write_all(&(e.len() as u32).to_le_bytes()).unwrap();
                output.write_all(e.as_bytes()).unwrap();
            }
        }
        output.flush().unwrap();
    }
}
