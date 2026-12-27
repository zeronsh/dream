use crate::legal::Refusal;
use crate::near::{Join, Near};
use crate::shader::{Access, Home, How, Input, Output, Seat, Shader, Stage, no_such};
use crate::shapes::{At, Shape};
use crate::sure::Fit;
use crate::past::heads_that_may_begin_at_the_last_numbers;
use crate::tree::{Cond, Step};
use dream_base::FxHashMap;
use dream_ir::{BinOp, Block, CastOp, Cc, Def, Fcc, Function, Inst, InstId, RmwOp, Term, Type, UnOp, Value};

type Id = u32;

pub(crate) mod op {
    pub const UNDEF: u16 = 1;
    pub const EXTENSION: u16 = 10;
    pub const EXT_INST_IMPORT: u16 = 11;
    pub const EXT_INST: u16 = 12;
    pub const MEMORY_MODEL: u16 = 14;
    pub const ENTRY_POINT: u16 = 15;
    pub const EXECUTION_MODE: u16 = 16;
    pub const CAPABILITY: u16 = 17;
    pub const TYPE_VOID: u16 = 19;
    pub const TYPE_BOOL: u16 = 20;
    pub const TYPE_INT: u16 = 21;
    pub const TYPE_FLOAT: u16 = 22;
    pub const TYPE_VECTOR: u16 = 23;
    pub const TYPE_IMAGE: u16 = 25;
    pub const TYPE_SAMPLER: u16 = 26;
    pub const TYPE_SAMPLED_IMAGE: u16 = 27;
    pub const TYPE_ARRAY: u16 = 28;
    pub const TYPE_RUNTIME_ARRAY: u16 = 29;
    pub const TYPE_STRUCT: u16 = 30;
    pub const TYPE_POINTER: u16 = 32;
    pub const TYPE_FUNCTION: u16 = 33;
    pub const CONSTANT_TRUE: u16 = 41;
    pub const CONSTANT_FALSE: u16 = 42;
    pub const CONSTANT: u16 = 43;
    pub const CONSTANT_COMPOSITE: u16 = 44;
    pub const SPEC_CONSTANT_TRUE: u16 = 48;
    pub const FUNCTION: u16 = 54;
    pub const FUNCTION_PARAMETER: u16 = 55;
    pub const FUNCTION_END: u16 = 56;
    pub const FUNCTION_CALL: u16 = 57;
    pub const VARIABLE: u16 = 59;
    pub const LOAD: u16 = 61;
    pub const STORE: u16 = 62;
    pub const ACCESS_CHAIN: u16 = 65;
    pub const DECORATE: u16 = 71;
    pub const MEMBER_DECORATE: u16 = 72;
    pub const VECTOR_SHUFFLE: u16 = 79;
    pub const COMPOSITE_CONSTRUCT: u16 = 80;
    pub const COMPOSITE_EXTRACT: u16 = 81;
    pub const COPY: u16 = 83;
    pub const SAMPLED_IMAGE: u16 = 86;
    pub const IMAGE_SAMPLE_EXPLICIT_LOD: u16 = 88;
    pub const IMAGE_COMPARE_EXPLICIT_LOD: u16 = 90;
    pub const IMAGE_FETCH: u16 = 95;
    pub const IMAGE_GATHER: u16 = 96;
    pub const IMAGE_WRITE: u16 = 99;
    pub const IMAGE_QUERY_SIZE_LOD: u16 = 103;
    pub const CONVERT_F_TO_U: u16 = 109;
    pub const CONVERT_F_TO_S: u16 = 110;
    pub const CONVERT_S_TO_F: u16 = 111;
    pub const CONVERT_U_TO_F: u16 = 112;
    pub const BITCAST: u16 = 124;
    pub const S_NEGATE: u16 = 126;
    pub const F_NEGATE: u16 = 127;
    pub const I_ADD: u16 = 128;
    pub const F_ADD: u16 = 129;
    pub const I_SUB: u16 = 130;
    pub const F_SUB: u16 = 131;
    pub const I_MUL: u16 = 132;
    pub const F_MUL: u16 = 133;
    pub const U_DIV: u16 = 134;
    pub const S_DIV: u16 = 135;
    pub const F_DIV: u16 = 136;
    pub const U_MOD: u16 = 137;
    pub const VECTOR_TIMES_SCALAR: u16 = 142;
    pub const U_MUL_EXTENDED: u16 = 151;
    pub const S_MUL_EXTENDED: u16 = 152;
    pub const LOGICAL_EQUAL: u16 = 164;
    pub const LOGICAL_NOT_EQUAL: u16 = 165;
    pub const LOGICAL_OR: u16 = 166;
    pub const LOGICAL_AND: u16 = 167;
    pub const LOGICAL_NOT: u16 = 168;
    pub const SELECT: u16 = 169;
    pub const I_EQUAL: u16 = 170;
    pub const I_NOT_EQUAL: u16 = 171;
    pub const U_GREATER: u16 = 172;
    pub const S_GREATER: u16 = 173;
    pub const U_GREATER_EQUAL: u16 = 174;
    pub const S_GREATER_EQUAL: u16 = 175;
    pub const U_LESS: u16 = 176;
    pub const S_LESS: u16 = 177;
    pub const U_LESS_EQUAL: u16 = 178;
    pub const S_LESS_EQUAL: u16 = 179;
    pub const F_EQUAL: u16 = 180;
    pub const F_NOT_EQUAL: u16 = 183;
    pub const F_LESS: u16 = 184;
    pub const F_GREATER: u16 = 186;
    pub const F_LESS_EQUAL: u16 = 188;
    pub const F_GREATER_EQUAL: u16 = 190;
    pub const SHIFT_RIGHT_LOGICAL: u16 = 194;
    pub const SHIFT_RIGHT_ARITHMETIC: u16 = 195;
    pub const SHIFT_LEFT_LOGICAL: u16 = 196;
    pub const BITWISE_OR: u16 = 197;
    pub const BITWISE_XOR: u16 = 198;
    pub const BITWISE_AND: u16 = 199;
    pub const NOT: u16 = 200;
    pub const BIT_FIELD_U_EXTRACT: u16 = 203;
    pub const BIT_REVERSE: u16 = 204;
    pub const BIT_COUNT: u16 = 205;
    pub const DPDX: u16 = 207;
    pub const DPDY: u16 = 208;
    pub const CONTROL_BARRIER: u16 = 224;
    pub const ATOMIC_LOAD: u16 = 227;
    pub const ATOMIC_STORE: u16 = 228;
    pub const ATOMIC_EXCHANGE: u16 = 229;
    pub const ATOMIC_COMPARE_EXCHANGE: u16 = 230;
    pub const ATOMIC_ADD: u16 = 234;
    pub const ATOMIC_SUB: u16 = 235;
    pub const ATOMIC_S_MIN: u16 = 236;
    pub const ATOMIC_U_MIN: u16 = 237;
    pub const ATOMIC_S_MAX: u16 = 238;
    pub const ATOMIC_U_MAX: u16 = 239;
    pub const ATOMIC_AND: u16 = 240;
    pub const ATOMIC_OR: u16 = 241;
    pub const ATOMIC_XOR: u16 = 242;
    pub const LOOP_MERGE: u16 = 246;
    pub const PHI: u16 = 245;
    pub const SELECTION_MERGE: u16 = 247;
    pub const LABEL: u16 = 248;
    pub const BRANCH: u16 = 249;
    pub const BRANCH_CONDITIONAL: u16 = 250;
    pub const KILL: u16 = 252;
    pub const RETURN: u16 = 253;
    pub const RETURN_VALUE: u16 = 254;
    pub const UNREACHABLE: u16 = 255;
    pub const NEAR_BALLOT: u16 = 339;
    pub const NEAR_BIT_COUNT: u16 = 342;
    pub const NEAR_ADD: u16 = 349;
    pub const NEAR_S_MIN: u16 = 353;
    pub const NEAR_U_MIN: u16 = 354;
    pub const NEAR_S_MAX: u16 = 356;
    pub const NEAR_U_MAX: u16 = 357;
    pub const NEAR_AND: u16 = 359;
    pub const NEAR_OR: u16 = 360;
    pub const NEAR_XOR: u16 = 361;
}

pub(crate) mod ext {
    pub const ROUND_EVEN: u32 = 2;
    pub const TRUNC: u32 = 3;
    pub const F_ABS: u32 = 4;
    pub const S_ABS: u32 = 5;
    pub const FLOOR: u32 = 8;
    pub const CEIL: u32 = 9;
    pub const SIN: u32 = 13;
    pub const COS: u32 = 14;
    pub const TAN: u32 = 15;
    pub const ASIN: u32 = 16;
    pub const ACOS: u32 = 17;
    pub const ATAN: u32 = 18;
    pub const SINH: u32 = 19;
    pub const COSH: u32 = 20;
    pub const TANH: u32 = 21;
    pub const ASINH: u32 = 22;
    pub const ACOSH: u32 = 23;
    pub const ATANH: u32 = 24;
    pub const ATAN2: u32 = 25;
    pub const POW: u32 = 26;
    pub const EXP: u32 = 27;
    pub const LOG: u32 = 28;
    pub const EXP2: u32 = 29;
    pub const LOG2: u32 = 30;
    pub const SQRT: u32 = 31;
    pub const U_MIN: u32 = 38;
    pub const S_MIN: u32 = 39;
    pub const U_MAX: u32 = 41;
    pub const S_MAX: u32 = 42;
    pub const FMA: u32 = 50;
    pub const FIND_I_LSB: u32 = 73;
    pub const FIND_U_MSB: u32 = 75;
    pub const N_MIN: u32 = 79;
    pub const N_MAX: u32 = 80;
    pub const N_CLAMP: u32 = 81;
}

const CLASS_UNIFORM_CONSTANT: u32 = 0;
const CLASS_INPUT: u32 = 1;
const CLASS_UNIFORM: u32 = 2;
const CLASS_OUTPUT: u32 = 3;
const CLASS_WORKGROUP: u32 = 4;
const CLASS_PRIVATE: u32 = 6;
const CLASS_FUNCTION: u32 = 7;
const CLASS_PUSH: u32 = 9;
const CLASS_STORAGE: u32 = 12;

const BUILTIN_POSITION: u32 = 0;
const BUILTIN_FRAG_COORD: u32 = 15;
const BUILTIN_FRONT: u32 = 17;
const BUILTIN_DEPTH: u32 = 22;
const BUILTIN_GROUP: u32 = 26;
const BUILTIN_GLOBAL: u32 = 28;
const BUILTIN_LANE: u32 = 29;
const BUILTIN_NEAR_SIZE: u32 = 36;
const BUILTIN_NEAR_GROUPS: u32 = 38;
const BUILTIN_NEAR_INDEX: u32 = 40;
const BUILTIN_NEAR_LANE: u32 = 41;
const BUILTIN_VERTEX: u32 = 42;
const BUILTIN_INSTANCE: u32 = 43;

const ASKS_FOR_TEXELS: &str = "asks_for_texels";
const SPEC_ASKS_FOR_TEXELS: u32 = 0;
const DECORATE_SPEC_ID: u32 = 1;
const DECORATE_BLOCK: u32 = 2;
const DECORATE_STRIDE: u32 = 6;
const DECORATE_BUILTIN: u32 = 11;
const DECORATE_FLAT: u32 = 14;
const DECORATE_NON_WRITABLE: u32 = 24;
const DECORATE_NEVER_READ: u32 = 25;
const DECORATE_LOCATION: u32 = 30;
const DECORATE_BINDING: u32 = 33;
const DECORATE_SET: u32 = 34;
const DECORATE_OFFSET: u32 = 35;
const DECORATE_NO_CONTRACTION: u32 = 42;

const TAKES_NEAR: u32 = 61;
const COUNTS_NEAR: u32 = 63;
const ASKS_NEAR: u32 = 64;
const ALL_OF_THEM: u32 = 0;
const THOSE_BEFORE: u32 = 2;
const NEAR_SCOPE: u32 = 3;

const KEEPS_NAN: u32 = 4466;
const WRITES_ANY_FORMAT: u32 = 56;
const MODE_KEEPS_NAN: u32 = 4461;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Vulkan {
    pub given_is_pushed: bool,
    pub given_offset: u32,
    pub near: u32,
    pub smooth: u32,
    pub exact: bool,
    pub keeps_nan: bool,
}
impl Default for Vulkan {
    fn default() -> Vulkan {
        Vulkan { given_is_pushed: true, given_offset: 0, near: crate::text::NEAR, smooth: crate::text::SMOOTH, exact: false, keeps_nan: false }
    }
}

#[derive(Default)]
struct Sections {
    marks: Vec<u32>,
    globals: Vec<u32>,
    variables: Vec<u32>,
    code: Vec<u32>,
}

const DONT_UNROLL: u32 = 2;

struct Writer<'a> {
    s: &'a Shader<'a>,
    v: &'a Vulkan,
    out: Sections,
    next: Id,
    known: FxHashMap<(u16, Vec<u32>), Id>,
    lib: Id,
    ids: Vec<Id>,
    homes: FxHashMap<Home, (Id, Id)>,
    wholes: FxHashMap<usize, Id>,
    pictures: FxHashMap<u32, Id>,
    samplers: FxHashMap<u32, Id>,
    writes_pictures: bool,
    inputs: FxHashMap<u32, Id>,
    seats_out: Vec<(Seat, Id)>,
    position: Id,
    targets: Vec<(Seat, Id)>,
    depth: Id,
    ways: Vec<Id>,
    faces: Vec<Id>,
    trouble: Id,
    index: Id,
    ended: bool,
    block: Id,
    run: Block,
    whole_already: Vec<Value>,
    queries: bool,
    stay_loops: Vec<Block>,
    near: Option<[Id; 4]>,
    near_kinds: Vec<u32>,
    alike: Vec<(i64, Id)>,
    beside: Vec<u32>,
}

pub(crate) fn put(to: &mut Vec<u32>, op: u16, words: &[u32]) {
    to.push((words.len() as u32 + 1) << 16 | op as u32);
    to.extend_from_slice(words);
}

fn text(name: &str) -> Vec<u32> {
    let mut bytes = name.as_bytes().to_vec();
    bytes.push(0);
    bytes.resize(bytes.len().next_multiple_of(4), 0);
    bytes.chunks(4).map(|b| u32::from_le_bytes(b.try_into().unwrap())).collect()
}

pub fn repeats(_: &Inst) -> bool {
    false
}

pub fn print(s: &Shader, v: &Vulkan, name: &str) -> Result<Vec<u32>, Refusal> {
    let mut w = Writer {
        s,
        v,
        out: Sections::default(),
        next: 1,
        known: FxHashMap::default(),
        lib: 0,
        ids: vec![0; s.f.values.len()],
        homes: FxHashMap::default(),
        wholes: FxHashMap::default(),
        pictures: FxHashMap::default(),
        samplers: FxHashMap::default(),
        writes_pictures: false,
        inputs: FxHashMap::default(),
        seats_out: vec![],
        position: 0,
        targets: vec![],
        depth: 0,
        ways: vec![],
        faces: vec![],
        trouble: 0,
        index: 0,
        ended: false,
        block: 0,
        run: Function::ENTRY,
        whole_already: vec![],
        queries: false,
        stay_loops: heads_that_may_begin_at_the_last_numbers(s.f),
        near: None,
        near_kinds: vec![],
        alike: vec![],
        beside: vec![],
    };
    w.lib = w.id();
    let main = w.id();
    w.interface();
    let void = w.global(op::TYPE_VOID, &[]);
    let shape = w.global(op::TYPE_FUNCTION, &[void]);
    let mut head = vec![];
    put(&mut head, op::FUNCTION, &[void, main, 0, shape]);
    let first = w.id();
    put(&mut head, op::LABEL, &[first]);
    w.block = first;
    w.locals();
    w.prologue();
    let steps = &s.tree.steps;
    w.steps(steps, 0, 0)?;
    if !w.ended {
        w.end(op::RETURN, &[]);
    }
    let mut all = vec![0x0723_0203, 0x0001_0300, 0, w.next, 0];
    put(&mut all, op::CAPABILITY, &[1]);
    if w.queries {
        put(&mut all, op::CAPABILITY, &[50]);
    }
    if w.writes_pictures {
        put(&mut all, op::CAPABILITY, &[WRITES_ANY_FORMAT]);
    }
    w.near_kinds.sort();
    w.near_kinds.iter().for_each(|k| put(&mut all, op::CAPABILITY, &[*k]));
    if v.keeps_nan {
        put(&mut all, op::CAPABILITY, &[KEEPS_NAN]);
        put(&mut all, op::EXTENSION, &text("SPV_KHR_float_controls"));
    }
    let mut lib = vec![w.lib];
    lib.extend(text("GLSL.std.450"));
    put(&mut all, op::EXT_INST_IMPORT, &lib);
    put(&mut all, op::MEMORY_MODEL, &[0, 1]);
    let model = match s.face.stage {
        Stage::Kernel(_) | Stage::Own => 5,
        Stage::Vertex => 0,
        Stage::Fragment => 4,
    };
    let mut entry = vec![model, main];
    entry.extend(text(name));
    entry.extend(&w.faces);
    put(&mut all, op::ENTRY_POINT, &entry);
    match s.face.stage {
        Stage::Kernel(n) => put(&mut all, op::EXECUTION_MODE, &[main, 17, n, s.face.down, 1]),
        Stage::Fragment => {
            put(&mut all, op::EXECUTION_MODE, &[main, 7]);
            if s.face.trouble.is_some() {
                put(&mut all, op::EXECUTION_MODE, &[main, 9]);
            }
            if s.sets_depth() {
                put(&mut all, op::EXECUTION_MODE, &[main, 12]);
            }
        }
        Stage::Vertex | Stage::Own => {}
    }
    if v.keeps_nan {
        put(&mut all, op::EXECUTION_MODE, &[main, MODE_KEEPS_NAN, 32]);
    }
    all.extend(&w.out.marks);
    all.extend(&w.out.globals);
    all.extend(&head);
    all.extend(&w.out.variables);
    all.extend(&w.out.code);
    put(&mut all, op::FUNCTION_END, &[]);
    all.extend(&w.beside);
    Ok(crate::slim::slim(all))
}

impl Writer<'_> {
    fn id(&mut self) -> Id {
        self.next += 1;
        self.next - 1
    }
    fn global(&mut self, op: u16, words: &[u32]) -> Id {
        if let Some(id) = self.known.get(&(op, words.to_vec())) {
            return *id;
        }
        let id = self.id();
        let at = matches!(op, op::CONSTANT | op::CONSTANT_TRUE | op::CONSTANT_FALSE | op::CONSTANT_COMPOSITE | op::SPEC_CONSTANT_TRUE) as usize;
        let mut all = words[..at].to_vec();
        all.push(id);
        all.extend(&words[at..]);
        put(&mut self.out.globals, op, &all);
        self.known.insert((op, words.to_vec()), id);
        id
    }
    fn ty(&mut self, ty: Type) -> Id {
        match ty {
            Type::B1 => self.global(op::TYPE_BOOL, &[]),
            Type::F32 => self.global(op::TYPE_FLOAT, &[32]),
            _ => self.global(op::TYPE_INT, &[32, 0]),
        }
    }
    fn vector(&mut self, ty: Type, n: u32) -> Id {
        let one = self.ty(ty);
        if n == 1 { one } else { self.global(op::TYPE_VECTOR, &[one, n]) }
    }
    fn pointer(&mut self, class: u32, to: Id) -> Id {
        self.global(op::TYPE_POINTER, &[class, to])
    }
    fn word(&mut self, k: u32) -> Id {
        let ty = self.ty(Type::I32);
        self.global(op::CONSTANT, &[ty, k])
    }
    fn real(&mut self, bits: u32) -> Id {
        let ty = self.ty(Type::F32);
        self.global(op::CONSTANT, &[ty, bits])
    }
    fn mark(&mut self, id: Id, words: &[u32]) {
        let mut all = vec![id];
        all.extend(words);
        put(&mut self.out.marks, op::DECORATE, &all);
    }
    fn variable(&mut self, class: u32, to: Id) -> Id {
        let ty = self.pointer(class, to);
        let id = self.id();
        put(if class == CLASS_FUNCTION { &mut self.out.variables } else { &mut self.out.globals }, op::VARIABLE, &[ty, id, class]);
        id
    }
    fn block_of(&mut self, one: Id, stride: u32, len: Option<u32>, only_read: bool, offset: u32, class: u32) -> Id {
        let list = self.id();
        match len {
            Some(n) => {
                let n = self.word(n);
                put(&mut self.out.globals, op::TYPE_ARRAY, &[list, one, n]);
            }
            None => put(&mut self.out.globals, op::TYPE_RUNTIME_ARRAY, &[list, one]),
        }
        self.mark(list, &[DECORATE_STRIDE, stride]);
        let block = self.id();
        put(&mut self.out.globals, op::TYPE_STRUCT, &[block, list]);
        self.mark(block, &[DECORATE_BLOCK]);
        put(&mut self.out.marks, op::MEMBER_DECORATE, &[block, 0, DECORATE_OFFSET, offset]);
        if only_read {
            put(&mut self.out.marks, op::MEMBER_DECORATE, &[block, 0, DECORATE_NON_WRITABLE]);
        }
        self.variable(class, block)
    }
    fn element(&mut self, shape: &Shape) -> Id {
        let parts: Vec<Id> = shape.parts.iter().map(|p| self.vector(p.ty, p.lanes as u32)).collect();
        if shape.is_one() {
            return parts[0];
        }
        let id = self.id();
        let mut all = vec![id];
        all.extend(parts);
        put(&mut self.out.globals, op::TYPE_STRUCT, &all);
        for (k, p) in shape.parts.iter().enumerate() {
            put(&mut self.out.marks, op::MEMBER_DECORATE, &[id, k as u32, DECORATE_OFFSET, p.at * 4]);
        }
        id
    }
    fn bound(&mut self, id: Id, place: u32) {
        self.mark(id, &[DECORATE_SET, self.s.face.group]);
        self.mark(id, &[DECORATE_BINDING, place]);
    }
    fn face(&mut self, class: u32, ty: Id, mark: u32, k: u32) -> Id {
        let id = self.variable(class, ty);
        self.mark(id, &[mark, k]);
        self.faces.push(id);
        id
    }

    fn interface(&mut self) {
        let s = self.s;
        for (h, shape) in &s.homes {
            let (h, ty) = (*h, shape.parts[0].ty);
            if let Home::Global(g) = h {
                let words = s.table(g);
                let one = self.ty(ty);
                let n = self.word(words.len() as u32);
                let list = self.global(op::TYPE_ARRAY, &[one, n]);
                let mut all = vec![list];
                for w in &words {
                    let k = if ty == Type::F32 { self.real(*w) } else { self.word(*w) };
                    all.push(k);
                }
                let value = self.global(op::CONSTANT_COMPOSITE, &all);
                let to = self.pointer(CLASS_PRIVATE, list);
                let id = self.id();
                put(&mut self.out.globals, op::VARIABLE, &[to, id, CLASS_PRIVATE, value]);
                self.homes.insert(h, (id, CLASS_PRIVATE));
            }
        }
        for i in &s.face.inputs {
            match *i {
                Input::Buffer { place, access, .. } => {
                    let h = Home::Buffer(place);
                    let Some(shape) = s.shape(h) else { continue };
                    let one = self.element(shape);
                    let id = self.block_of(one, shape.stride * 4, None, access == Access::Reads, 0, CLASS_STORAGE);
                    self.bound(id, place);
                    self.homes.insert(h, (id, CLASS_STORAGE));
                }
                Input::Shared { place, .. } => {
                    let h = Home::Shared(place);
                    let Some(shape) = s.shape(h) else { continue };
                    let one = self.ty(shape.parts[0].ty);
                    let n = self.word(s.shared_words(place));
                    let list = self.global(op::TYPE_ARRAY, &[one, n]);
                    let id = self.variable(CLASS_WORKGROUP, list);
                    self.homes.insert(h, (id, CLASS_WORKGROUP));
                }
                Input::Given if s.homes.iter().any(|x| x.0 == Home::Given) => {
                    let one = self.ty(Type::I32);
                    let words = s.face.given.div_ceil(4);
                    let (class, from) = if self.v.given_is_pushed { (CLASS_PUSH, self.v.given_offset) } else { (CLASS_UNIFORM, 0) };
                    let id = self.block_of(one, 4, Some(words), false, from, class);
                    if !self.v.given_is_pushed {
                        self.bound(id, s.face.given_at);
                    }
                    self.homes.insert(Home::Given, (id, class));
                }
                Input::Picture { place } | Input::Shadow { place } | Input::Numbers { place } | Input::Canvas { place } => {
                    let image = self.image(*i);
                    let id = self.variable(CLASS_UNIFORM_CONSTANT, image);
                    self.bound(id, place);
                    self.pictures.insert(place, id);
                    if matches!(i, Input::Canvas { .. }) {
                        self.mark(id, &[DECORATE_NEVER_READ]);
                        self.writes_pictures = true;
                    }
                }
                _ => {}
            }
        }
        if let Some(place) = s.face.trouble {
            let one = self.ty(Type::I32);
            self.trouble = self.block_of(one, 4, Some(1), false, 0, CLASS_STORAGE);
            self.bound(self.trouble, place);
        }
        for l in &s.seen_in {
            let ty = self.vector(l.ty, l.parts as u32);
            let id = self.face(CLASS_INPUT, ty, DECORATE_LOCATION, l.location);
            if l.ty != Type::F32 {
                self.mark(id, &[DECORATE_FLAT]);
            }
            self.inputs.insert(l.location, id);
        }
        for l in &s.seen_out {
            let ty = self.vector(l.ty, l.parts as u32);
            let id = self.face(CLASS_OUTPUT, ty, DECORATE_LOCATION, l.location);
            if l.ty != Type::F32 {
                self.mark(id, &[DECORATE_FLAT]);
            }
            self.seats_out.push((*l, id));
        }
        let four = self.vector(Type::F32, 4);
        match s.face.stage {
            Stage::Vertex => self.position = self.face(CLASS_OUTPUT, four, DECORATE_BUILTIN, BUILTIN_POSITION),
            Stage::Fragment => {
                for l in &s.targets {
                    let ty = self.vector(l.ty, 4);
                    let id = self.face(CLASS_OUTPUT, ty, DECORATE_LOCATION, l.location);
                    self.targets.push((*l, id));
                }
                if s.sets_depth() {
                    let real = self.ty(Type::F32);
                    self.depth = self.face(CLASS_OUTPUT, real, DECORATE_BUILTIN, BUILTIN_DEPTH);
                }
            }
            Stage::Kernel(_) | Stage::Own => {}
        }
    }

    fn image(&mut self, i: Input) -> Id {
        let real = self.ty(if matches!(i, Input::Numbers { .. }) { Type::I32 } else { Type::F32 });
        let (depth, used) = (matches!(i, Input::Shadow { .. }) as u32, if matches!(i, Input::Canvas { .. }) { 2 } else { 1 });
        self.global(op::TYPE_IMAGE, &[real, 1, depth, 0, 0, used, 0])
    }

    fn locals(&mut self) {
        let s = self.s;
        for (h, shape) in &s.homes {
            let (h, ty) = (*h, shape.parts[0].ty);
            if let Home::Slot(slot) = h {
                let one = self.ty(ty);
                let n = self.word(s.slot_words(slot));
                let list = self.global(op::TYPE_ARRAY, &[one, n]);
                let id = self.variable(CLASS_FUNCTION, list);
                self.homes.insert(h, (id, CLASS_FUNCTION));
            }
        }
        for v in s.f.values.ids().filter(|v| matches!(s.how[*v], How::Kept | How::Param)) {
            let ty = self.ty(s.f.ty(v));
            self.ids[v.0 as usize] = self.variable(CLASS_FUNCTION, ty);
        }
        let word = self.ty(Type::I32);
        for _ in 0..s.tree.ways {
            let id = self.variable(CLASS_FUNCTION, word);
            self.ways.push(id);
        }
    }

    fn code(&mut self, op: u16, words: &[u32]) {
        put(&mut self.out.code, op, words);
    }
    fn make(&mut self, op: u16, ty: Id, words: &[u32]) -> Id {
        let id = self.id();
        let mut all = vec![ty, id];
        all.extend(words);
        self.code(op, &all);
        id
    }
    fn lib(&mut self, which: u32, ty: Id, words: &[u32]) -> Id {
        let mut all = vec![self.lib, which];
        all.extend(words);
        self.make(op::EXT_INST, ty, &all)
    }
    fn end(&mut self, op: u16, words: &[u32]) {
        self.code(op, words);
        self.ended = true;
    }
    fn start(&mut self, label: Id) {
        self.code(op::LABEL, &[label]);
        self.ended = false;
        self.block = label;
    }

    fn builtin(&mut self, which: u32, ty: Type, n: u32) -> Id {
        let ty = self.vector(ty, n);
        let id = self.face(CLASS_INPUT, ty, DECORATE_BUILTIN, which);
        self.make(op::LOAD, ty, &[id])
    }
    fn needs_near(&mut self, kind: u32) {
        if !self.near_kinds.contains(&kind) {
            self.near_kinds.push(kind);
        }
    }
    fn first_near(&mut self) -> Id {
        let [_, size, index, _] = self.near.unwrap();
        let word = self.ty(Type::I32);
        self.make(op::I_MUL, word, &[index, size])
    }
    fn prologue(&mut self) {
        let s = self.s;
        let word = self.ty(Type::I32);
        let (mut pixel, mut spot) = (0, 0);
        if s.asks_near() {
            self.needs_near(TAKES_NEAR);
            self.near = Some([BUILTIN_NEAR_LANE, BUILTIN_NEAR_SIZE, BUILTIN_NEAR_INDEX, BUILTIN_NEAR_GROUPS].map(|b| self.builtin(b, Type::I32, 1)));
        }
        for (v, i) in s.f.blocks[dream_ir::Function::ENTRY].params.iter().zip(&s.face.inputs) {
            if s.how[*v] != How::Input {
                continue;
            }
            let ty = self.ty(s.f.ty(*v));
            let id = match *i {
                Input::Index => {
                    let Stage::Kernel(n) = s.face.stage else { continue };
                    if self.index == 0 {
                        let id = self.builtin(BUILTIN_GLOBAL, Type::I32, 3);
                        let x = self.make(op::COMPOSITE_EXTRACT, word, &[id, 0]);
                        let y = self.make(op::COMPOSITE_EXTRACT, word, &[id, 1]);
                        let row = self.word(n * crate::text::groups_of_a_row(n));
                        let down = self.make(op::I_MUL, word, &[y, row]);
                        self.index = self.make(op::I_ADD, word, &[x, down]);
                    }
                    self.index
                }
                Input::Column | Input::Row => {
                    if spot == 0 {
                        spot = self.builtin(BUILTIN_GLOBAL, Type::I32, 3);
                    }
                    self.make(op::COMPOSITE_EXTRACT, word, &[spot, matches!(i, Input::Row) as u32])
                }
                Input::Lane if self.near.is_some() => {
                    let (first, own) = (self.first_near(), self.near.unwrap()[0]);
                    self.make(op::I_ADD, word, &[first, own])
                }
                Input::Lane => self.builtin(BUILTIN_LANE, Type::I32, 1),
                Input::Group => {
                    let Stage::Kernel(n) = s.face.stage else { continue };
                    let id = self.builtin(BUILTIN_GROUP, Type::I32, 3);
                    let x = self.make(op::COMPOSITE_EXTRACT, word, &[id, 0]);
                    let y = self.make(op::COMPOSITE_EXTRACT, word, &[id, 1]);
                    let row = self.word(crate::text::groups_of_a_row(n));
                    let down = self.make(op::I_MUL, word, &[y, row]);
                    self.make(op::I_ADD, word, &[x, down])
                }
                Input::Vertex => self.builtin(BUILTIN_VERTEX, Type::I32, 1),
                Input::Instance => self.builtin(BUILTIN_INSTANCE, Type::I32, 1),
                Input::Front => self.builtin(BUILTIN_FRONT, Type::B1, 1),
                Input::Pixel(k) => {
                    if pixel == 0 {
                        pixel = self.builtin(BUILTIN_FRAG_COORD, Type::F32, 4);
                    }
                    self.make(op::COMPOSITE_EXTRACT, ty, &[pixel, k as u32])
                }
                Input::Seen { location, part } => {
                    let l = *s.seen_in.iter().find(|l| l.location == location).unwrap();
                    let from = self.inputs[&location];
                    if l.parts == 1 {
                        self.make(op::LOAD, ty, &[from])
                    } else {
                        let to = self.pointer(CLASS_INPUT, ty);
                        let k = self.word(part as u32);
                        let at = self.make(op::ACCESS_CHAIN, to, &[from, k]);
                        self.make(op::LOAD, ty, &[at])
                    }
                }
                Input::Buffer { .. } | Input::Shared { .. } | Input::Given | Input::Picture { .. } | Input::Shadow { .. } | Input::Numbers { .. } | Input::Canvas { .. } | Input::Own(_) | Input::Lent(_) => 0,
            };
            self.ids[v.0 as usize] = id;
        }
    }

    fn steps(&mut self, steps: &[Step], out: Id, again: Id) -> Result<(), Refusal> {
        for step in steps {
            if self.ended {
                return Ok(());
            }
            match step {
                Step::Run(b) => {
                    self.run = *b;
                    for &i in &self.s.f.blocks[*b].insts {
                        self.inst(i)?;
                    }
                }
                Step::Give(b) => {
                    let moves = self.s.moves(*b);
                    let mut all = vec![];
                    for (_, a) in &moves {
                        all.push(self.value(*a)?);
                    }
                    for ((p, _), a) in moves.iter().zip(all) {
                        self.code(op::STORE, &[self.ids[p.0 as usize], a]);
                    }
                }
                Step::Go(way, k) => {
                    let k = self.word(*k);
                    self.code(op::STORE, &[self.ways[*way as usize], k]);
                }
                Step::Leave => self.end(op::BRANCH, &[out]),
                Step::Again => self.end(op::BRANCH, &[again]),
                Step::Next(_) => unreachable!("what comes before the next round is written there"),
                Step::Never => self.back(None)?,
                Step::Return(b) => self.back(Some(*b))?,
                Step::Loop(all) => {
                    let (inner, last) = match &all[..] {
                        [inner @ .., Step::Next(last)] => (inner, &last[..]),
                        _ => (&all[..], &[][..]),
                    };
                    let (head, body, next, after) = (self.id(), self.id(), self.id(), self.id());
                    self.end(op::BRANCH, &[head]);
                    self.start(head);
                    let stays = matches!(inner.first(), Some(Step::Run(b)) if self.stay_loops.contains(b));
                    self.code(op::LOOP_MERGE, &[after, next, if stays { DONT_UNROLL } else { 0 }]);
                    self.end(op::BRANCH, &[body]);
                    self.start(body);
                    self.steps(inner, after, next)?;
                    if !self.ended {
                        self.end(op::BRANCH, &[next]);
                    }
                    self.start(next);
                    self.steps(last, 0, 0)?;
                    self.end(op::BRANCH, &[head]);
                    self.start(after);
                    if !leaves(inner) {
                        self.end(op::UNREACHABLE, &[]);
                    }
                }
                Step::If(c, yes, no) => {
                    if yes.is_empty() && no.is_empty() {
                        continue;
                    }
                    let (c, turned) = match *c {
                        Cond::Is(v) => (self.value(v)?, false),
                        Cond::Not(v) => (self.value(v)?, true),
                        Cond::Went(w, k) => {
                            let word = self.ty(Type::I32);
                            let bit = self.ty(Type::B1);
                            let way = self.make(op::LOAD, word, &[self.ways[w as usize]]);
                            let k = self.word(k);
                            (self.make(op::I_EQUAL, bit, &[way, k]), false)
                        }
                    };
                    let after = self.id();
                    let labels = [yes, no].map(|side| if side.is_empty() { after } else { self.id() });
                    self.code(op::SELECTION_MERGE, &[after, 0]);
                    let [x, y] = if turned { [labels[1], labels[0]] } else { labels };
                    self.end(op::BRANCH_CONDITIONAL, &[c, x, y]);
                    let mut arrives = yes.is_empty() || no.is_empty();
                    for (side, label) in [yes, no].into_iter().zip(labels) {
                        if side.is_empty() {
                            continue;
                        }
                        self.start(label);
                        self.steps(side, out, again)?;
                        if !self.ended {
                            arrives = true;
                            self.end(op::BRANCH, &[after]);
                        }
                    }
                    self.start(after);
                    if !arrives {
                        self.end(op::UNREACHABLE, &[]);
                    }
                }
            }
        }
        Ok(())
    }

    fn back(&mut self, from: Option<Block>) -> Result<(), Refusal> {
        let s = self.s;
        let mut values = vec![];
        if let Some(b) = from
            && let Term::Ret(l) = s.f.blocks[b].term
        {
            for v in &s.f.vals[l] {
                values.push(self.value(*v)?);
            }
        }
        let real = self.ty(Type::F32);
        let four = self.vector(Type::F32, 4);
        let find = |w: &mut Self, wanted: Output, ty: Type| {
            let k = s.face.outputs.iter().position(|o| *o == wanted);
            k.and_then(|k| values.get(k).copied()).unwrap_or_else(|| match (wanted, ty) {
                (Output::Color { part: 3, .. }, Type::F32) => w.real(1.0f32.to_bits()),
                (Output::Color { part: 3, .. }, _) => w.word(1),
                (_, Type::F32) => w.real(0),
                _ => w.word(0),
            })
        };
        _ = real;
        match s.face.stage {
            Stage::Kernel(_) | Stage::Own => {}
            Stage::Vertex => {
                let all: Vec<Id> = (0..4).map(|k| find(self, Output::Position(k), Type::F32)).collect();
                let at = self.make(op::COMPOSITE_CONSTRUCT, four, &all);
                self.code(op::STORE, &[self.position, at]);
                let is_lost = from.is_none_or(|b| s.f.blocks[b].insts.iter().any(|i| s.tells(*i)));
                if is_lost {
                    self.end(op::RETURN, &[]);
                    return Ok(());
                }
                for (l, id) in self.seats_out.clone() {
                    let parts: Vec<Id> = (0..l.parts).map(|part| find(self, Output::Seen { location: l.location, part }, l.ty)).collect();
                    let ty = self.vector(l.ty, l.parts as u32);
                    let v = if l.parts == 1 { parts[0] } else { self.make(op::COMPOSITE_CONSTRUCT, ty, &parts) };
                    self.code(op::STORE, &[id, v]);
                }
            }
            Stage::Fragment => {
                if let Some(k) = s.face.outputs.iter().position(|o| *o == Output::Keeps) {
                    let known = from.and_then(|b| if let Term::Ret(l) = s.f.blocks[b].term { s.f.as_iconst(s.f.vals[l][k]) } else { None });
                    match (values.get(k).copied(), known) {
                        (None, _) | (_, Some(0)) => {
                            self.end(op::KILL, &[]);
                            return Ok(());
                        }
                        (_, Some(_)) => {}
                        (Some(c), None) => {
                            let (after, gone) = (self.id(), self.id());
                            self.code(op::SELECTION_MERGE, &[after, 0]);
                            self.end(op::BRANCH_CONDITIONAL, &[c, after, gone]);
                            self.start(gone);
                            self.end(op::KILL, &[]);
                            self.start(after);
                        }
                    }
                } else if from.is_none() {
                    self.end(op::KILL, &[]);
                    return Ok(());
                }
                for (l, id) in self.targets.clone() {
                    let all: Vec<Id> = (0..4).map(|part| find(self, Output::Color { target: l.location, part }, l.ty)).collect();
                    let ty = self.vector(l.ty, 4);
                    let c = self.make(op::COMPOSITE_CONSTRUCT, ty, &all);
                    self.code(op::STORE, &[id, c]);
                }
                if s.sets_depth() {
                    let depth = find(self, Output::Depth, Type::F32);
                    self.code(op::STORE, &[self.depth, depth]);
                }
            }
        }
        self.end(op::RETURN, &[]);
        Ok(())
    }

    fn value(&mut self, v: Value) -> Result<Id, Refusal> {
        let s = self.s;
        match s.f.def_inst(v) {
            Some(Inst::Iconst(Type::B1, k)) => {
                let ty = self.ty(Type::B1);
                return Ok(self.global(if k & 1 != 0 { op::CONSTANT_TRUE } else { op::CONSTANT_FALSE }, &[ty]));
            }
            Some(Inst::Iconst(_, k)) => return Ok(self.word(k as u32)),
            Some(Inst::Fconst(_, k)) => return Ok(self.real(k as u32)),
            _ => {}
        }
        if matches!(s.how[v], How::Kept | How::Param) {
            let ty = self.ty(s.f.ty(v));
            return Ok(self.make(op::LOAD, ty, &[self.ids[v.0 as usize]]));
        }
        Ok(self.ids[v.0 as usize])
    }

    fn index(&mut self, at: &At, stride: u32) -> Result<Id, Refusal> {
        let word = self.ty(Type::I32);
        let element = at.disp.div_euclid(stride as i32) as u32;
        let mut sum = None;
        for (x, scale) in at.terms() {
            let mut own = self.value(x)?;
            if scale != stride {
                let k = self.word(scale / stride);
                own = self.make(op::I_MUL, word, &[own, k]);
            }
            sum = Some(sum.map_or(own, |s| self.make(op::I_ADD, word, &[s, own])));
        }
        let more = self.word(element);
        Ok(match sum {
            None => more,
            Some(s) if element == 0 => s,
            Some(s) => self.make(op::I_ADD, word, &[s, more]),
        })
    }
    fn chain(&mut self, at: &At, is_whole: bool) -> Result<Id, Refusal> {
        let (id, class) = self.homes[&at.home];
        let mut all = vec![id];
        if matches!(class, CLASS_STORAGE | CLASS_PUSH | CLASS_UNIFORM) {
            all.push(self.word(0));
        }
        if at.home == Home::Given {
            all.push(self.index(at, 1)?);
            let one = self.ty(Type::I32);
            let to = self.pointer(class, one);
            all.insert(0, to);
            let id = self.id();
            all.insert(1, id);
            self.code(op::ACCESS_CHAIN, &all);
            return Ok(id);
        }
        let shape = self.s.shape(at.home).unwrap();
        let reached = shape.reached(at);
        let part = shape.parts[reached.part];
        all.push(self.index(at, shape.stride)?);
        if !shape.is_one() {
            all.push(self.word(reached.part as u32));
        }
        if part.lanes > 1 && !is_whole {
            all.push(self.word(reached.lane as u32));
        }
        let one = self.vector(part.ty, if is_whole { part.lanes as u32 } else { 1 });
        let to = self.pointer(class, one);
        Ok(self.make(op::ACCESS_CHAIN, to, &all))
    }
    fn place(&mut self, p: Value) -> Result<Id, Refusal> {
        let at = self.s.at[p].unwrap();
        self.chain(&at, false)
    }
    fn seen_as(&mut self, v: Id, from: Type, to: Type) -> Id {
        if from == to {
            return v;
        }
        let ty = self.ty(to);
        self.make(op::BITCAST, ty, &[v])
    }
    fn count(&mut self, v: Value) -> Result<Id, Refusal> {
        if let Some(k) = self.s.f.as_iconst(v) {
            return Ok(self.word(k as u32 & 31));
        }
        let is_small = matches!(self.s.f.def_inst(v), Some(Inst::Bin(BinOp::And, _, k)) if self.s.f.as_iconst(k).is_some_and(|k| (0..32).contains(&k)));
        let id = self.value(v)?;
        if is_small {
            return Ok(id);
        }
        let (word, most) = (self.ty(Type::I32), self.word(31));
        Ok(self.make(op::BITWISE_AND, word, &[id, most]))
    }

    fn inst(&mut self, i: InstId) -> Result<(), Refusal> {
        let s = self.s;
        let node = s.f.insts[i];
        let first = node.first;
        let (word, bit, real) = (self.ty(Type::I32), self.ty(Type::B1), self.ty(Type::F32));
        let (scope, relaxed) = (self.word(1), self.word(0));
        match node.op {
            Inst::Store(v, p, ..) => {
                let kind = s.kind(&s.at[p].unwrap());
                if let Some((_, whole, is_here)) = s.whole_at(i) {
                    if !is_here {
                        return Ok(());
                    }
                    let lanes = s.lanes(&whole.at);
                    let mut all = vec![];
                    for i in &whole.lanes[..lanes as usize] {
                        let Inst::Store(v, ..) = s.f.insts[*i].op else { unreachable!() };
                        let x = self.value(v)?;
                        all.push(self.seen_as(x, s.f.ty(v), kind));
                    }
                    let ty = self.vector(kind, lanes as u32);
                    let x = self.make(op::COMPOSITE_CONSTRUCT, ty, &all);
                    let at = self.chain(&whole.at, true)?;
                    self.code(op::STORE, &[at, x]);
                    return Ok(());
                }
                let x = self.value(v)?;
                let x = self.seen_as(x, s.f.ty(v), kind);
                let at = self.place(p)?;
                self.code(op::STORE, &[at, x]);
                return Ok(());
            }
            Inst::Load(..) if let Some((k, whole, true)) = s.whole_at(i) => {
                let ty = self.vector(s.kind(&whole.at), s.lanes(&whole.at) as u32);
                let at = self.chain(&whole.at, true)?;
                let id = self.make(op::LOAD, ty, &[at]);
                self.wholes.insert(k, id);
                if matches!(s.how[first], How::Unused | How::Inline) {
                    return Ok(());
                }
            }
            Inst::AtomicStore(v, p, _) => {
                let x = self.value(v)?;
                let at = self.place(p)?;
                self.code(op::ATOMIC_STORE, &[at, scope, relaxed, x]);
                return Ok(());
            }
            Inst::CmpXchg(p, e, x, _) => {
                let (e, x) = (self.value(e)?, self.value(x)?);
                let at = self.place(p)?;
                let old = self.make(op::ATOMIC_COMPARE_EXCHANGE, word, &[at, scope, relaxed, relaxed, x, e]);
                self.bind(first, old);
                let second = Value(first.0 + 1);
                if s.how[second] != How::Unused {
                    let hit = self.make(op::I_EQUAL, bit, &[old, e]);
                    self.bind(second, hit);
                }
                return Ok(());
            }
            Inst::Call(..) if s.tells(i) => {
                if s.face.trouble.is_some() {
                    let mut args = vec![];
                    s.f.operands(&node.op, |v| args.push(v));
                    let k = self.value(args[0])?;
                    let to = self.pointer(CLASS_STORAGE, word);
                    let at = self.make(op::ACCESS_CHAIN, to, &[self.trouble, relaxed, relaxed]);
                    self.code(op::ATOMIC_STORE, &[at, scope, relaxed, k]);
                }
                return Ok(());
            }
            Inst::Call(..) if s.near(&node.op) == Some(Near::Meet) => {
                let (near, how) = (self.word(NEAR_SCOPE), self.word(0x108));
                self.code(op::CONTROL_BARRIER, &[near, near, how]);
                return Ok(());
            }
            Inst::Call(..) if s.meets(&node.op) => {
                let (group, how) = (self.word(2), self.word(if s.meets_far(&node.op) { 0x148 } else { 0x108 }));
                self.code(op::CONTROL_BARRIER, &[group, group, how]);
                return Ok(());
            }
            Inst::Call(..) if s.called(&node.op) == Some("paint") => {
                let mut args = vec![];
                s.f.operands(&node.op, |v| args.push(v));
                let (picture, _) = self.picture(args[0], &node.op)?;
                let mut all = vec![];
                for v in &args[1..] {
                    all.push(self.value(*v)?);
                }
                let (two, four) = (self.vector(Type::I32, 2), self.vector(Type::F32, 4));
                let at = self.make(op::COMPOSITE_CONSTRUCT, two, &all[..2]);
                let color = self.make(op::COMPOSITE_CONSTRUCT, four, &all[2..]);
                self.code(op::IMAGE_WRITE, &[picture, at, color]);
                return Ok(());
            }
            Inst::Call(..) if matches!(s.called(&node.op), Some("compare" | "depth")) => {
                if s.how[first] == How::Unused {
                    return Ok(());
                }
                let mut args = vec![];
                s.f.operands(&node.op, |v| args.push(v));
                let (picture, image) = self.picture(args[0], &node.op)?;
                let (x, y) = (self.value(args[1])?, self.value(args[2])?);
                let id = if s.called(&node.op) == Some("depth") {
                    let (two, four, zero) = (self.vector(Type::I32, 2), self.vector(Type::F32, 4), self.word(0));
                    let at = self.make(op::COMPOSITE_CONSTRUCT, two, &[x, y]);
                    let all = self.make(op::IMAGE_FETCH, four, &[picture, at, 2, zero]);
                    self.make(op::COMPOSITE_EXTRACT, real, &[all, 0])
                } else {
                    let sampler = self.sampler(crate::text::SHADED);
                    let both = self.global(op::TYPE_SAMPLED_IMAGE, &[image]);
                    let both = self.make(op::SAMPLED_IMAGE, both, &[picture, sampler]);
                    let two = self.vector(Type::F32, 2);
                    let at = self.make(op::COMPOSITE_CONSTRUCT, two, &[x, y]);
                    let (depth, zero) = (self.value(args[3])?, self.real(0));
                    self.make(op::IMAGE_COMPARE_EXPLICIT_LOD, real, &[both, at, depth, 2, zero])
                };
                self.bind(first, id);
                return Ok(());
            }
            Inst::Call(..) if node.count != 1 => return self.many(i),
            Inst::AtomicRmw(..) | Inst::AtomicLoad(..) => {}
            _ if node.count == 0 || matches!(s.how[first], How::Unused | How::Inline) => return Ok(()),
            Inst::Cast(CastOp::FpToSi | CastOp::FpToUi, ..) => {
                return if self.whole_already.contains(&first) { Ok(()) } else { self.wholes(i) };
            }
            _ => {}
        }
        let id = self.result(i, word, bit, real)?;
        self.bind(first, id);
        Ok(())
    }
    fn bind(&mut self, v: Value, id: Id) {
        match self.s.how[v] {
            How::Kept => {
                let to = self.ids[v.0 as usize];
                self.code(op::STORE, &[to, id]);
            }
            How::Let => self.ids[v.0 as usize] = id,
            _ => {}
        }
    }

    fn result(&mut self, i: InstId, word: Id, bit: Id, real: Id) -> Result<Id, Refusal> {
        use BinOp::*;
        let s = self.s;
        let node = s.f.insts[i];
        let ty = s.f.ty(node.first);
        let (scope, relaxed) = (self.word(1), self.word(0));
        let own = self.ty(ty);
        let binary = |w: &mut Self, op: u16, a: Value, b: Value| -> Result<Id, Refusal> {
            let (x, y) = (w.value(a)?, w.value(b)?);
            Ok(w.make(op, own, &[x, y]))
        };
        let from_lib = |w: &mut Self, which: u32, args: &[Value]| -> Result<Id, Refusal> {
            let mut all = vec![];
            for a in args {
                all.push(w.value(*a)?);
            }
            Ok(w.lib(which, own, &all))
        };
        Ok(match node.op {
            Inst::Load(ty, p, ..) => {
                let kind = s.kind(&s.at[p].unwrap());
                let one = self.ty(kind);
                let x = match s.whole_of.get(&i) {
                    Some((k, lane)) => self.make(op::COMPOSITE_EXTRACT, one, &[self.wholes[k], *lane as u32]),
                    None => {
                        let at = self.place(p)?;
                        self.make(op::LOAD, one, &[at])
                    }
                };
                self.seen_as(x, kind, ty)
            }
            Inst::AtomicLoad(_, p, _) => {
                let at = self.place(p)?;
                self.make(op::ATOMIC_LOAD, word, &[at, scope, relaxed])
            }
            Inst::AtomicRmw(o, p, v, _) => {
                let x = self.value(v)?;
                let at = self.place(p)?;
                let o = match o {
                    RmwOp::Add => op::ATOMIC_ADD,
                    RmwOp::Sub => op::ATOMIC_SUB,
                    RmwOp::And => op::ATOMIC_AND,
                    RmwOp::Or => op::ATOMIC_OR,
                    RmwOp::Xor => op::ATOMIC_XOR,
                    RmwOp::Xchg => op::ATOMIC_EXCHANGE,
                    RmwOp::SMin => op::ATOMIC_S_MIN,
                    RmwOp::UMin => op::ATOMIC_U_MIN,
                    RmwOp::SMax => op::ATOMIC_S_MAX,
                    RmwOp::UMax => op::ATOMIC_U_MAX,
                };
                self.make(o, word, &[at, scope, relaxed, x])
            }
            Inst::Bin(o, a, b) if ty == Type::B1 => match o {
                And => binary(self, op::LOGICAL_AND, a, b)?,
                Or => binary(self, op::LOGICAL_OR, a, b)?,
                Xor if s.f.as_iconst(b).is_some_and(|k| k & 1 != 0) => {
                    let x = self.value(a)?;
                    self.make(op::LOGICAL_NOT, bit, &[x])
                }
                Xor => binary(self, op::LOGICAL_NOT_EQUAL, a, b)?,
                _ => return Err(no_such(&node.op)),
            },
            Inst::Bin(o @ (Shl | LShr | AShr), a, b) => {
                let (x, y) = (self.value(a)?, self.count(b)?);
                let o = match o {
                    Shl => op::SHIFT_LEFT_LOGICAL,
                    LShr => op::SHIFT_RIGHT_LOGICAL,
                    _ => op::SHIFT_RIGHT_ARITHMETIC,
                };
                self.make(o, word, &[x, y])
            }
            Inst::Bin(o @ (Rotl | Rotr), a, b) => {
                let (x, y) = (self.value(a)?, self.count(b)?);
                let back = match s.f.as_iconst(b) {
                    Some(k) => self.word(-(k as i32) as u32 & 31),
                    None => {
                        let (zero, most) = (self.word(0), self.word(31));
                        let back = self.make(op::I_SUB, word, &[zero, y]);
                        self.make(op::BITWISE_AND, word, &[back, most])
                    }
                };
                let (up, down) = if o == Rotl { (y, back) } else { (back, y) };
                let p = self.make(op::SHIFT_LEFT_LOGICAL, word, &[x, up]);
                let q = self.make(op::SHIFT_RIGHT_LOGICAL, word, &[x, down]);
                self.make(op::BITWISE_OR, word, &[p, q])
            }
            Inst::Bin(AndNot, a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                let y = self.make(op::NOT, word, &[y]);
                self.make(op::BITWISE_AND, word, &[x, y])
            }
            Inst::Bin(o @ (UMulHi | SMulHi), a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                let pair = self.global(op::TYPE_STRUCT, &[word, word]);
                let both = self.make(if o == UMulHi { op::U_MUL_EXTENDED } else { op::S_MUL_EXTENDED }, pair, &[x, y]);
                self.make(op::COMPOSITE_EXTRACT, word, &[both, 1])
            }
            Inst::Bin(o @ (FMin | FMax), a, b) => {
                let solid = s.f.def_inst(b).is_some_and(|op| matches!(op, Inst::Fconst(_, k) if !f32::from_bits(k as u32).is_nan() && k << 1 != 0));
                if solid {
                    return from_lib(self, if o == FMin { ext::N_MIN } else { ext::N_MAX }, &[a, b]);
                }
                let (x, y) = (self.value(a)?, self.value(b)?);
                let mut c = self.make(if o == FMin { op::F_LESS } else { op::F_GREATER }, bit, &[x, y]);
                if !s.is_fixed_number(b) {
                    c = self.told_from_least(c, y, word, bit);
                }
                self.make(op::SELECT, real, &[c, x, y])
            }
            Inst::Bin(And, a, b) if let Some(bits) = s.lowest_of_clamped(a, b) => {
                let x = self.value(a)?;
                let (first, count) = (self.word(0), self.word(bits));
                self.make(op::BIT_FIELD_U_EXTRACT, word, &[x, first, count])
            }
            Inst::Bin(SRem, a, b) => {
                let (x, y) = (self.value(a)?, self.value(b)?);
                let turns = self.make(op::S_DIV, word, &[x, y]);
                let taken = self.make(op::I_MUL, word, &[turns, y]);
                self.make(op::I_SUB, word, &[x, taken])
            }
            Inst::Bin(o, a, b) => {
                let direct = match o {
                    Add => op::I_ADD,
                    Sub => op::I_SUB,
                    Mul => op::I_MUL,
                    UDiv => op::U_DIV,
                    SDiv => op::S_DIV,
                    URem => op::U_MOD,
                    And => op::BITWISE_AND,
                    Or => op::BITWISE_OR,
                    Xor => op::BITWISE_XOR,
                    FAdd => op::F_ADD,
                    FSub => op::F_SUB,
                    FMul => op::F_MUL,
                    FDiv => op::F_DIV,
                    UMin | UMax | SMin | SMax => {
                        let which = match o {
                            UMin => ext::U_MIN,
                            UMax => ext::U_MAX,
                            SMin => ext::S_MIN,
                            _ => ext::S_MAX,
                        };
                        return from_lib(self, which, &[a, b]);
                    }
                    _ => return Err(no_such(&node.op)),
                };
                let id = binary(self, direct, a, b)?;
                if self.v.exact && o.is_float() {
                    self.mark(id, &[DECORATE_NO_CONTRACTION]);
                }
                id
            }
            Inst::Un(o, a) => {
                let x = self.value(a)?;
                match o {
                    UnOp::Neg => self.make(op::S_NEGATE, word, &[x]),
                    UnOp::Not => self.make(op::NOT, word, &[x]),
                    UnOp::FNeg => self.make(op::F_NEGATE, real, &[x]),
                    UnOp::Popcnt => self.make(op::BIT_COUNT, word, &[x]),
                    UnOp::Bitrev => self.make(op::BIT_REVERSE, word, &[x]),
                    UnOp::Clz => {
                        let top = self.lib(ext::FIND_U_MSB, word, &[x]);
                        let most = self.word(31);
                        self.make(op::I_SUB, word, &[most, top])
                    }
                    UnOp::Ctz => {
                        let low = self.lib(ext::FIND_I_LSB, word, &[x]);
                        let most = self.word(32);
                        self.lib(ext::U_MIN, word, &[low, most])
                    }
                    UnOp::Abs => self.lib(ext::S_ABS, word, &[x]),
                    UnOp::FAbs => self.lib(ext::F_ABS, real, &[x]),
                    UnOp::FSqrt => self.lib(ext::SQRT, real, &[x]),
                    UnOp::FFloor => self.lib(ext::FLOOR, real, &[x]),
                    UnOp::FCeil => self.lib(ext::CEIL, real, &[x]),
                    UnOp::FTrunc => self.lib(ext::TRUNC, real, &[x]),
                    UnOp::FRound => self.lib(ext::ROUND_EVEN, real, &[x]),
                    UnOp::Bswap | UnOp::MoveMask => return Err(no_such(&node.op)),
                }
            }
            Inst::Fma(a, b, c) => from_lib(self, ext::FMA, &[a, b, c])?,
            Inst::Cmp(cc, a, b) if s.f.ty(a) == Type::B1 => match cc {
                Cc::Eq => binary(self, op::LOGICAL_EQUAL, a, b)?,
                Cc::Ne => binary(self, op::LOGICAL_NOT_EQUAL, a, b)?,
                _ => return Err(no_such(&node.op)),
            },
            Inst::Cmp(cc, a, b) => {
                let o = match cc {
                    Cc::Eq => op::I_EQUAL,
                    Cc::Ne => op::I_NOT_EQUAL,
                    Cc::Slt => op::S_LESS,
                    Cc::Sle => op::S_LESS_EQUAL,
                    Cc::Sgt => op::S_GREATER,
                    Cc::Sge => op::S_GREATER_EQUAL,
                    Cc::Ult => op::U_LESS,
                    Cc::Ule => op::U_LESS_EQUAL,
                    Cc::Ugt => op::U_GREATER,
                    Cc::Uge => op::U_GREATER_EQUAL,
                };
                binary(self, o, a, b)?
            }
            Inst::Fcmp(cc @ (Fcc::Eq | Fcc::Ne), a, b) if a == b && !self.v.keeps_nan => {
                let x = self.value(a)?;
                self.is_number(x, cc == Fcc::Eq, word, bit)
            }
            Inst::Fcmp(cc, a, b) => {
                let o = match cc {
                    Fcc::Eq => op::F_EQUAL,
                    Fcc::Ne => op::F_NOT_EQUAL,
                    Fcc::Lt => op::F_LESS,
                    Fcc::Le => op::F_LESS_EQUAL,
                    Fcc::Gt => op::F_GREATER,
                    Fcc::Ge => op::F_GREATER_EQUAL,
                    Fcc::Ord | Fcc::Uno => return Err(no_such(&node.op)),
                };
                let c = binary(self, o, a, b)?;
                if !matches!(cc, Fcc::Eq | Fcc::Ne) && s.are_chosen(a, b) {
                    let otherwise = self.value(if s.is_fixed_number(b) { a } else { b })?;
                    self.told_from_least(c, otherwise, word, bit)
                } else {
                    c
                }
            }
            Inst::Select(c, a, b) => {
                let (c, a, b) = (self.value(c)?, self.value(a)?, self.value(b)?);
                self.make(op::SELECT, own, &[c, a, b])
            }
            Inst::Cast(o, to, a) => {
                let from = s.f.ty(a);
                let x = self.value(a)?;
                match o {
                    CastOp::Zext | CastOp::Sext if from == Type::B1 => {
                        let on = self.word(if o == CastOp::Zext { 1 } else { u32::MAX });
                        let off = self.word(0);
                        self.make(op::SELECT, word, &[x, on, off])
                    }
                    CastOp::Trunc if to == Type::B1 => {
                        let one = self.word(1);
                        let low = self.make(op::BITWISE_AND, word, &[x, one]);
                        let zero = self.word(0);
                        self.make(op::I_NOT_EQUAL, bit, &[low, zero])
                    }
                    CastOp::Bitcast => self.seen_as(x, from, to),
                    CastOp::SiToFp => self.make(op::CONVERT_S_TO_F, real, &[x]),
                    CastOp::UiToFp => self.make(op::CONVERT_U_TO_F, real, &[x]),
                    _ => return Err(no_such(&node.op)),
                }
            }
            Inst::Call(..) => {
                let mut args = vec![];
                s.f.operands(&node.op, |v| args.push(v));
                if let Some(near) = s.near(&node.op) {
                    return self.near(near, &args, own);
                }
                let which = match s.called(&node.op).unwrap_or("") {
                    ASKS_FOR_TEXELS => {
                        let is_new = !self.known.contains_key(&(op::SPEC_CONSTANT_TRUE, vec![own]));
                        let asks = self.global(op::SPEC_CONSTANT_TRUE, &[own]);
                        if is_new {
                            self.mark(asks, &[DECORATE_SPEC_ID, SPEC_ASKS_FOR_TEXELS]);
                        }
                        return Ok(asks);
                    }
                    "sin" => ext::SIN,
                    "cos" => ext::COS,
                    "tan" => ext::TAN,
                    "asin" => ext::ASIN,
                    "acos" => ext::ACOS,
                    "atan" => ext::ATAN,
                    "sinh" => ext::SINH,
                    "cosh" => ext::COSH,
                    "tanh" => ext::TANH,
                    "asinh" => ext::ASINH,
                    "acosh" => ext::ACOSH,
                    "atanh" => ext::ATANH,
                    "atan2" => ext::ATAN2,
                    "pow" => ext::POW,
                    "exp" => ext::EXP,
                    "exp2" => ext::EXP2,
                    "log" => ext::LOG,
                    "log2" => ext::LOG2,
                    "min" => ext::N_MIN,
                    "max" => ext::N_MAX,
                    name @ ("dfdx" | "dfdy") => {
                        let x = self.value(args[0])?;
                        return Ok(self.make(if name == "dfdx" { op::DPDX } else { op::DPDY }, real, &[x]));
                    }
                    _ => return Err(no_such(&node.op)),
                };
                from_lib(self, which, &args)?
            }
            op => return Err(no_such(&op)),
        })
    }

    fn told_from_least(&mut self, c: Id, otherwise: Id, word: Id, bit: Id) -> Id {
        if self.v.keeps_nan {
            return c;
        }
        let is = self.is_number(otherwise, true, word, bit);
        self.make(op::LOGICAL_AND, bit, &[c, is])
    }
    fn is_number(&mut self, x: Id, is: bool, word: Id, bit: Id) -> Id {
        let bits = self.make(op::BITCAST, word, &[x]);
        let (most, endless) = (self.word(0x7fff_ffff), self.word(0x7f80_0000));
        let size = self.make(op::BITWISE_AND, word, &[bits, most]);
        self.make(if is { op::U_LESS_EQUAL } else { op::U_GREATER }, bit, &[size, endless])
    }
    fn wholes(&mut self, i: InstId) -> Result<(), Refusal> {
        let s = self.s;
        let of = |i: InstId| match s.f.insts[i].op {
            Inst::Cast(o @ (CastOp::FpToSi | CastOp::FpToUi), _, x) => Some((s.f.insts[i].first, x, s.whole.fit(i, o))),
            _ => None,
        };
        let insts = &s.f.blocks[self.run].insts;
        let at = insts.iter().position(|j| *j == i).unwrap();
        let is_known = |x: Value| !matches!(s.f.values[x].def, Def::Inst(j, _) if insts[at..].contains(&j));
        let all: Vec<_> = insts[at..].iter().filter_map(|j| of(*j)).filter(|(v, x, ..)| is_known(*x) && !matches!(s.how[*v], How::Unused | How::Inline)).collect();
        let (word, bit, real) = (self.ty(Type::I32), self.ty(Type::B1), self.ty(Type::F32));
        let mut asked = vec![];
        let mut fits = 0;
        for (v, x, fit) in all {
            let signed = fit.signed;
            self.whole_already.push(v);
            let mut x = self.value(x)?;
            if fit.is_proven {
                let r = self.make(if signed { op::CONVERT_F_TO_S } else { op::CONVERT_F_TO_U }, word, &[x]);
                self.bind(v, r);
                continue;
            }
            if s.f.blocks[self.run].cold {
                let r = self.whole(x, fit, word, bit, real);
                self.bind(v, r);
                continue;
            }
            let (size, limit) = if signed {
                (self.lib(ext::F_ABS, real, &[x]), 2147483648.0f32)
            } else {
                let zero = self.real(0);
                x = self.lib(ext::N_MAX, real, &[x, zero]);
                (x, 4294967296.0)
            };
            let limit = self.real(limit.to_bits());
            let is_near = self.make(op::F_LESS, bit, &[size, limit]);
            fits = if fits == 0 { is_near } else { self.make(op::LOGICAL_AND, bit, &[fits, is_near]) };
            asked.push((v, x, fit));
        }
        if asked.is_empty() {
            return Ok(());
        }
        let (near, far, after) = (self.id(), self.id(), self.id());
        self.code(op::SELECTION_MERGE, &[after, 0]);
        self.end(op::BRANCH_CONDITIONAL, &[fits, near, far]);
        self.start(near);
        let quick: Vec<Id> = asked.iter().map(|(_, x, fit)| self.make(if fit.signed { op::CONVERT_F_TO_S } else { op::CONVERT_F_TO_U }, word, &[*x])).collect();
        self.end(op::BRANCH, &[after]);
        self.start(far);
        let slow: Vec<Id> = asked.iter().map(|(_, x, fit)| self.whole(*x, *fit, word, bit, real)).collect();
        self.end(op::BRANCH, &[after]);
        self.start(after);
        let made: Vec<Id> = quick.iter().zip(&slow).map(|(a, b)| self.make(op::PHI, word, &[*a, near, *b, far])).collect();
        for ((v, ..), id) in asked.iter().zip(made) {
            self.bind(*v, id);
        }
        Ok(())
    }
    fn whole(&mut self, x: Id, fit: Fit, word: Id, bit: Id, real: Id) -> Id {
        let signed = fit.signed;
        let (low, high, limit, most) = if signed { (-2147483648.0f32, 2147483520.0f32, 2147483648.0f32, i32::MAX as u32) } else { (0.0, 4294967040.0, 4294967296.0, u32::MAX) };
        let (low, high, limit, most) = (self.real(low.to_bits()), self.real(high.to_bits()), self.real(limit.to_bits()), self.word(most));
        let near = self.lib(ext::N_CLAMP, real, &[x, low, high]);
        let r = self.make(if signed { op::CONVERT_F_TO_S } else { op::CONVERT_F_TO_U }, word, &[near]);
        let r = if fit.is_below {
            r
        } else {
            let over = self.make(op::F_GREATER_EQUAL, bit, &[x, limit]);
            self.make(op::SELECT, word, &[over, most, r])
        };
        if !signed || fit.is_number {
            return r;
        }
        let same = if self.v.keeps_nan { self.make(op::F_EQUAL, bit, &[x, x]) } else { self.is_number(x, true, word, bit) };
        let zero = self.word(0);
        self.make(op::SELECT, word, &[same, r, zero])
    }

    fn picture(&mut self, v: Value, op: &Inst) -> Result<(Id, Id), Refusal> {
        let s = self.s;
        let Def::Param(_, k) = s.f.values[v].def else { return Err(no_such(op)) };
        let i = s.face.inputs[k as usize];
        let (Input::Picture { place } | Input::Shadow { place } | Input::Numbers { place } | Input::Canvas { place }) = i else { return Err(no_such(op)) };
        let image = self.image(i);
        Ok((self.make(op::LOAD, image, &[self.pictures[&place]]), image))
    }
    fn sampler(&mut self, place: u32) -> Id {
        let kind = self.global(op::TYPE_SAMPLER, &[]);
        let id = match self.samplers.get(&place) {
            Some(id) => *id,
            None => {
                let id = self.variable(CLASS_UNIFORM_CONSTANT, kind);
                self.bound(id, place);
                self.samplers.insert(place, id);
                id
            }
        };
        self.make(op::LOAD, kind, &[id])
    }

    fn near(&mut self, near: Near, args: &[Value], own: Id) -> Result<Id, Refusal> {
        let [lane, size, index, groups] = self.near.unwrap();
        let scope = self.word(NEAR_SCOPE);
        Ok(match near {
            Near::Lane => lane,
            Near::Many => size,
            Near::Index => index,
            Near::First => self.first_near(),
            Near::Groups => groups,
            Near::Fold(join) => {
                self.needs_near(COUNTS_NEAR);
                let x = self.value(args[1])?;
                let which = match join {
                    Join::Add => op::NEAR_ADD,
                    Join::And => op::NEAR_AND,
                    Join::Or => op::NEAR_OR,
                    Join::Xor => op::NEAR_XOR,
                    Join::UMin => op::NEAR_U_MIN,
                    Join::UMax => op::NEAR_U_MAX,
                    Join::SMin => op::NEAR_S_MIN,
                    Join::SMax => op::NEAR_S_MAX,
                };
                self.make(which, own, &[scope, ALL_OF_THEM, x])
            }
            Near::Before => {
                self.needs_near(COUNTS_NEAR);
                let x = self.value(args[0])?;
                self.make(op::NEAR_ADD, own, &[scope, THOSE_BEFORE, x])
            }
            Near::Rank => {
                self.needs_near(ASKS_NEAR);
                let all = args.iter().map(|a| self.value(*a)).collect::<Result<Vec<Id>, _>>()?;
                let four = self.vector(Type::I32, 4);
                let votes = self.make(op::COMPOSITE_CONSTRUCT, four, &all);
                self.make(op::NEAR_BIT_COUNT, own, &[scope, THOSE_BEFORE, votes])
            }
            Near::Voters => {
                self.needs_near(ASKS_NEAR);
                let all = args.iter().map(|a| self.value(*a)).collect::<Result<Vec<Id>, _>>()?;
                let four = self.vector(Type::I32, 4);
                let votes = self.make(op::COMPOSITE_CONSTRUCT, four, &all);
                self.make(op::NEAR_BIT_COUNT, own, &[scope, ALL_OF_THEM, votes])
            }
            Near::Votes | Near::Alike | Near::Packed | Near::Meet => unreachable!(),
        })
    }

    fn alike_by(&mut self, bits: i64) -> Id {
        let (four, word, bit) = (self.vector(Type::I32, 4), self.ty(Type::I32), self.ty(Type::B1));
        let (scope, zero, one) = (self.word(NEAR_SCOPE), self.word(0), self.word(1));
        let yes = self.global(op::CONSTANT_TRUE, &[bit]);
        let shape = self.global(op::TYPE_FUNCTION, &[four, word]);
        let main = std::mem::take(&mut self.out.code);
        let (of, digit, label) = (self.id(), self.id(), self.id());
        self.code(op::FUNCTION, &[four, of, 0, shape]);
        self.code(op::FUNCTION_PARAMETER, &[word, digit]);
        self.code(op::LABEL, &[label]);
        let mut all = self.make(op::NEAR_BALLOT, four, &[scope, yes]);
        for k in 0..bits as u32 {
            let by = self.word(k);
            let own = if k == 0 { digit } else { self.make(op::SHIFT_RIGHT_LOGICAL, word, &[digit, by]) };
            let own = self.make(op::BITWISE_AND, word, &[own, one]);
            let is_set = self.make(op::I_NOT_EQUAL, bit, &[own, zero]);
            let votes = self.make(op::NEAR_BALLOT, four, &[scope, is_set]);
            let turned = self.make(op::I_SUB, word, &[own, one]);
            let turned = self.make(op::COMPOSITE_CONSTRUCT, four, &[turned; 4]);
            let votes = self.make(op::BITWISE_XOR, four, &[votes, turned]);
            all = self.make(op::BITWISE_AND, four, &[all, votes]);
        }
        self.code(op::RETURN_VALUE, &[all]);
        self.code(op::FUNCTION_END, &[]);
        let made = std::mem::replace(&mut self.out.code, main);
        self.beside.extend(made);
        self.alike.push((bits, of));
        of
    }

    fn many(&mut self, i: InstId) -> Result<(), Refusal> {
        let s = self.s;
        let node = s.f.insts[i];
        if node.results().all(|r| s.how[r] == How::Unused) {
            return Ok(());
        }
        let mut args = vec![];
        s.f.operands(&node.op, |v| args.push(v));
        if let Some(which @ (Near::Votes | Near::Alike)) = s.near(&node.op) {
            self.needs_near(ASKS_NEAR);
            let (four, word, scope) = (self.vector(Type::I32, 4), self.ty(Type::I32), self.word(NEAR_SCOPE));
            let x = self.value(args[0])?;
            let all = if which == Near::Votes {
                self.make(op::NEAR_BALLOT, four, &[scope, x])
            } else {
                let Some(bits) = s.f.as_iconst(args[1]).filter(|k| (0..=32).contains(k)) else { return Err(no_such(&node.op)) };
                let known = self.alike.iter().find(|a| a.0 == bits).map(|a| a.1);
                let of = known.unwrap_or_else(|| self.alike_by(bits));
                self.make(op::FUNCTION_CALL, four, &[of, x])
            };
            for (k, r) in node.results().enumerate().filter(|(_, r)| s.how[*r] != How::Unused) {
                let x = self.make(op::COMPOSITE_EXTRACT, word, &[all, k as u32]);
                self.bind(r, x);
            }
            return Ok(());
        }
        let name = s.called(&node.op).unwrap_or("").to_string();
        let kind = s.kind_of_picture(args[0]);
        let (real, one) = (self.ty(Type::F32), self.ty(kind));
        let four = self.vector(kind, 4);
        let word = self.ty(Type::I32);
        let (picture, image) = self.picture(args[0], &node.op)?;
        let (all, one) = match &name[..] {
            "sample" => {
                let Some(smooth) = s.f.as_iconst(args[3]).map(|k| k & 1 != 0) else {
                    return Err(Refusal { message: "chooses while it runs how a picture is read".into(), span: s.f.spans[i] });
                };
                let sampler = self.sampler(if smooth { self.v.smooth } else { self.v.near });
                let both = self.global(op::TYPE_SAMPLED_IMAGE, &[image]);
                let both = self.make(op::SAMPLED_IMAGE, both, &[picture, sampler]);
                let (x, y) = (self.value(args[1])?, self.value(args[2])?);
                let two = self.vector(Type::F32, 2);
                let at = self.make(op::COMPOSITE_CONSTRUCT, two, &[x, y]);
                let zero = self.real(0);
                (self.make(op::IMAGE_SAMPLE_EXPLICIT_LOD, four, &[both, at, 2, zero]), real)
            }
            "gather" => {
                let Some(part) = s.f.as_iconst(args[3]).filter(|k| (0..4).contains(k)) else {
                    return Err(Refusal { message: "chooses while it runs which part of a picture it gathers".into(), span: s.f.spans[i] });
                };
                let sampler = self.sampler(self.v.near);
                let both = self.global(op::TYPE_SAMPLED_IMAGE, &[image]);
                let both = self.make(op::SAMPLED_IMAGE, both, &[picture, sampler]);
                let (x, y) = (self.value(args[1])?, self.value(args[2])?);
                let two = self.vector(Type::F32, 2);
                let at = self.make(op::COMPOSITE_CONSTRUCT, two, &[x, y]);
                let part = self.word(part as u32);
                (self.make(op::IMAGE_GATHER, four, &[both, at, part]), one)
            }
            "fetch" => {
                let (x, y) = (self.value(args[1])?, self.value(args[2])?);
                let two = self.vector(Type::I32, 2);
                let at = self.make(op::COMPOSITE_CONSTRUCT, two, &[x, y]);
                let zero = self.word(0);
                (self.make(op::IMAGE_FETCH, four, &[picture, at, 2, zero]), one)
            }
            "size" => {
                self.queries = true;
                let two = self.vector(Type::I32, 2);
                let zero = self.word(0);
                (self.make(op::IMAGE_QUERY_SIZE_LOD, two, &[picture, zero]), word)
            }
            _ => return Err(no_such(&node.op)),
        };
        for (k, r) in node.results().enumerate() {
            if s.how[r] != How::Unused {
                let x = self.make(op::COMPOSITE_EXTRACT, one, &[all, k as u32]);
                self.bind(r, x);
            }
        }
        Ok(())
    }
}

fn leaves(steps: &[Step]) -> bool {
    steps.iter().any(|s| match s {
        Step::Leave => true,
        Step::If(_, a, b) => leaves(a) || leaves(b),
        _ => false,
    })
}
