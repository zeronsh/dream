use dream_base::Symbol;

macro_rules! intrinsics {
    ($($v:ident = $t:expr),* $(,)?) => {
        #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
        pub enum Intrinsic { $($v),* }
        impl Intrinsic {
            pub const ALL: &'static [Intrinsic] = &[$(Intrinsic::$v),*];
            pub fn name(self) -> &'static str { match self { $(Intrinsic::$v => $t),* } }
            pub fn from_name(s: Symbol) -> Option<Intrinsic> { match s.as_str() { $($t => Some(Intrinsic::$v),)* _ => None } }
        }
    };
}
intrinsics! {
    SizeOf = "size_of", AlignOf = "align_of", TypeName = "type_name", IsCopy = "is_copy", IsLinear = "is_linear", IsHidden = "is_hidden", TypeTable = "type_table", TableBehind = "table_behind", Behind = "behind",
    PtrLoad = "ptr_load", PtrPeek = "ptr_peek", PtrStore = "ptr_store", PtrAdd = "ptr_add", PtrCast = "ptr_cast", LooseCast = "loose_cast", PtrToInt = "ptr_to_int", IntToPtr = "int_to_ptr",
    PtrCopy = "ptr_copy", PtrMove = "ptr_move", PtrSet = "ptr_set", PtrEqBytes = "ptr_eq_bytes", PtrCmpBytes = "ptr_cmp_bytes", AddrOf = "addr_of", AddrOfMut = "addr_of_mut",
    RefPlace = "ref_place", RefLoad = "ref_load", SliceFromRaw = "slice_from_raw", SlicePtr = "slice_ptr", StrFromBytes = "str_from_bytes", StrBytes = "str_bytes", MutSliceFromRaw = "mut_slice_from_raw",
    Clz = "clz", Ctz = "ctz", Popcnt = "popcnt", Bswap = "bswap", Bitrev = "bitrev", Rotl = "rotl", Rotr = "rotr", ExtractBits = "extract_bits", DepositBits = "deposit_bits",
    MulWide = "mul_wide", AddOverflow = "add_overflow", SubOverflow = "sub_overflow", MulOverflow = "mul_overflow", AddCarry = "add_carry", SubBorrow = "sub_borrow",
    Min = "min", Max = "max", Abs = "abs", Sqrt = "sqrt", Fma = "fma", Floor = "floor", Ceil = "ceil", Trunc = "trunc", Round = "round", Copysign = "copysign",
    FloatBits = "float_bits", FloatFromBits = "float_from_bits",
    SimdSplat = "simd_splat", SimdLoad = "simd_load", SimdStore = "simd_store", SimdAdd = "simd_add", SimdSub = "simd_sub", SimdMul = "simd_mul", SimdDiv = "simd_div",
    SimdAnd = "simd_and", SimdOr = "simd_or", SimdXor = "simd_xor", SimdAndNot = "simd_andnot", SimdShl = "simd_shl", SimdShr = "simd_shr",
    SimdEq = "simd_eq", SimdLt = "simd_lt", SimdGt = "simd_gt", SimdMin = "simd_min", SimdMax = "simd_max", SimdSelect = "simd_select", SimdMask = "simd_mask", SimdMaskWide = "simd_mask_wide",
    SimdShuffleBytes = "simd_shuffle_bytes", SimdExtract = "simd_extract", SimdInsert = "simd_insert", SimdReduceAdd = "simd_reduce_add", SimdFma = "simd_fma", SimdCast = "simd_cast",
    SimdAddSat = "simd_add_sat", SimdSubSat = "simd_sub_sat", SimdMulHigh = "simd_mul_high", SimdNeg = "simd_neg", SimdNarrow = "simd_narrow", SimdReinterpret = "simd_reinterpret", SimdSteps = "simd_steps",
    SimdLow = "simd_low", SimdHigh = "simd_high", SimdJoin = "simd_join", SimdPermute = "simd_permute", SimdPick = "simd_pick", SimdBits = "simd_bits", SimdReduceMin = "simd_reduce_min", SimdReduceMax = "simd_reduce_max",
    CpuFeatures = "cpu_features", CarrylessLow = "carryless_low", CarrylessHigh = "carryless_high", MultiplyLow52 = "multiply_low_52", MultiplyHigh52 = "multiply_high_52", Crc32cWord = "crc32c_word", ShaMessageFirst = "sha_message_first", ShaMessageSecond = "sha_message_second", ShaRounds = "sha_rounds",
    ShaHash = "sha_hash", ShaHashSecond = "sha_hash_second", ShaSchedule = "sha_schedule", Sha512Hash = "sha_512_hash", Sha512HashSecond = "sha_512_hash_second", Sha512MessageFirst = "sha_512_message_first", Sha512Schedule = "sha_512_schedule",
    AesRound = "aes_round", AesLastRound = "aes_last_round", AesUndoRound = "aes_undo_round", AesUndoLastRound = "aes_undo_last_round",
    AtomicLoad = "atomic_load", AtomicPeek = "atomic_peek", AtomicObserve = "atomic_observe", AtomicStore = "atomic_store", AtomicPut = "atomic_put", AtomicPublish = "atomic_publish", AtomicTally = "atomic_tally", AtomicAdd = "atomic_add", AtomicSub = "atomic_sub", AtomicAnd = "atomic_and", AtomicOr = "atomic_or", AtomicXchg = "atomic_xchg", AtomicCas = "atomic_cas", AtomicChange = "atomic_change", AtomicReplace = "atomic_replace", VolatileLoad = "volatile_load", HeldLoad = "held_load", VolatileStore = "volatile_store", Fence = "fence", FenceOf = "fence_of", Publish = "publish",
    MainAddr = "main_addr", Syscall = "syscall", CCall = "c_call", WindowsCall = "windows_call", WindowsCallAt = "windows_call_at", Foreign = "foreign", ForeignWaits = "foreign_waits", ForeignVariadic = "foreign_variadic", ForeignPointer = "foreign_pointer", Machine = "machine", PreservedRegisters = "preserved_registers", MachinePure = "machine_pure", ForeignPlace = "foreign_place", OwnPlace = "own_place", OwnPlaceOfThread = "own_place_of_thread", OwnPlacesOfThreads = "own_places_of_threads", ForeignEntry = "foreign_entry", ForeignClosure = "foreign_closure", OnMacos = "on_macos", OnIos = "on_ios", OnAndroid = "on_android", OnFreebsd = "on_freebsd", OnBsd = "on_bsd", OnWindows = "on_windows", OnLibc = "on_libc", InLibrary = "in_library", OnArm = "on_arm", OnRiscv = "on_riscv", OnX64 = "on_x64", BeforeAvx = "before_avx", ForDebug = "for_debug", ClosesWhatEnded = "closes_what_ended", ClosesEveryPage = "closes_every_page", Interpreted = "interpreted", OnWasm = "on_wasm", OnWeb = "on_web", ForSize = "for_size", EnteredByC = "entered_by_c", OnCard = "on_card", CardCall = "card_call", CardMade = "card_made", CardEarly = "card_early", OnCores = "on_cores", OnBare = "on_bare", Privileged = "privileged", InterruptAddr = "interrupt_addr", ByCores = "by_cores", CrossesCores = "crosses_cores", WaitsElsewhere = "waits_elsewhere", MayWait = "may_wait", HostCall = "host_call", MemoryGrow = "memory_grow", MemorySize = "memory_size", ThreadPtr = "thread_ptr", WatchTable = "watch_table", CoverTable = "cover_table", PowersTable = "powers_table", OrderTable = "order_table", SwitchStack = "switch_stack", SwitchTask = "switch_task", FnAddr = "fn_addr", CallAddr = "call_addr", CallCode = "call_code", CallSystem = "call_system", StackNeed = "stack_need", EntryStack = "entry_stack", Trap = "trap", TrapElsewhere = "trap_elsewhere", Unreachable = "unreachable", Likely = "likely", Unlikely = "unlikely", Prefetch = "prefetch", Pause = "pause", CycleCount = "cycle_count", BlackBox = "black_box",
    ServiceData = "service_data", SpentBuffer = "spent_buffer", Dispose = "dispose", OwnsMemory = "owns_memory", IsAssociative = "is_associative", OrdersNumbers = "orders_numbers", OrdersByNumber = "orders_by_number", OrdersFloats = "orders_floats", OrderNumber = "order_number", OrdersByText = "orders_by_text", OrderText = "order_text", Zeroed = "zeroed", Blank = "blank",
    TypeInfo = "type_info", TokenOp = "token_op", CodeOp = "code_op", IsWritten = "is_written",
}

impl Intrinsic {
    pub fn is_address(self) -> bool { matches!(self, Intrinsic::AddrOf | Intrinsic::AddrOfMut) }
    pub fn stated(self) -> &'static str { if self.is_address() { Intrinsic::AddrOf.name() } else { self.name() } }
}
