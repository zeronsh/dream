mod common;
use common::{Programs, Engine, can_run, elements_fill_words, has_floats, run_on, singled, tamed, Way};
use dream_gpu::{Code, Target, Tongue, Vulkan};
use dream_interp::diff::{Campaign, check_native};
use dream_interp::fuzz::Case;
use dream_ir::verify;

fn setting(name: &str, default: u64) -> u64 {
    std::env::var(name).map_or(default, |s| s.parse().unwrap())
}
fn first() -> u64 {
    setting("FUZZ_FIRST", 0)
}
fn count(default: u64) -> u64 {
    setting("FUZZ_COUNT", default)
}

fn fitted(which: Engine, c: &Case) -> Case {
    let mut c = c.clone();
    singled(&mut c.module);
    tamed(&mut c.module, which);
    let fill = c.module.bodies[c.entry].as_ref().is_some_and(|f| f.insts.len() % 4 != 0);
    elements_fill_words(&mut c.module, c.entry, fill);
    c
}
fn runs(c: &Case, way: Way) -> bool {
    verify::module(&c.module).is_ok() && can_run(c, way)
}
fn check(which: Engine, c: &Case, way: Way) -> Result<(), String> {
    let c = fitted(which, c);
    let rounds_floats = which == Engine::Chrome && std::env::var_os("DREAM_REAL_CARD").is_some();
    if !runs(&c, way) || rounds_floats && has_floats(&c.module) {
        return Ok(());
    }
    let on = |way: Way| check_native(&c, &|m, f, mem| run_on(which, m, f, mem, way));
    on(way).or_else(|e| {
        let is_known = which == Engine::Vulkan || which == Engine::Direct && has_card(Engine::Vulkan) && check_native(&c, &|m, f, mem| run_on(Engine::Vulkan, m, f, mem, way)).is_err();
        if !is_known {
            return Err(e);
        }
        if on(Way::Hidden).is_err() || check_native(&c, &|m, f, mem| run_on(Engine::Strict, m, f, mem, way)).is_err() {
            return Err(e);
        }
        println!("the driver follows a loop wrongly whose first number it knows");
        Ok(())
    })
}
fn has_card(which: Engine) -> bool {
    let has = common::has_card(which);
    if !has {
        common::skipped(&format!("programs for the GPU by {which:?}"), "it is not on this system");
    }
    has
}
fn plain(campaign: Campaign) {
    if has_card(Engine::Vulkan) {
        campaign.expect_clean(&|c| check(Engine::Vulkan, c, Way::Plain));
    }
}
fn optimized(campaign: Campaign) {
    if has_card(Engine::Vulkan) {
        campaign.expect_clean(&|c| check(Engine::Vulkan, c, Way::Optimized));
    }
}
fn on(which: Engine, campaign: Campaign, way: Way) {
    if has_card(which) {
        campaign.expect_clean(&|c| check(which, c, way));
    }
}
fn in_chrome(campaign: Campaign, way: Way) {
    on(Engine::Chrome, campaign, way);
}
fn by_metal(campaign: Campaign, way: Way) {
    on(Engine::Metal, campaign, way);
}

#[test]
fn random_programs() {
    plain(Programs::new(first(), count(300)));
}
#[test]
fn optimized_random_programs() {
    optimized(Programs::new(first(), count(300)));
}
#[test]
fn loop_kernels() {
    optimized(Programs::kernels(first(), count(300)));
}
#[test]
fn edge_cases() {
    plain(Programs::edges(first(), count(300)));
}
#[test]
fn native_programs() {
    optimized(Programs::native(first(), count(300)));
}
fn strictly(campaign: Campaign) {
    on(Engine::Strict, campaign.clone(), Way::Plain);
    on(Engine::Strict, campaign, Way::Optimized);
}
#[test]
fn programs_leave_nothing_open() {
    strictly(Programs::new(first(), count(300)));
}
#[test]
fn kernels_leave_nothing_open() {
    strictly(Programs::kernels(first(), count(300)));
}
#[test]
fn edges_leave_nothing_open() {
    strictly(Programs::edges(first(), count(300)));
}
#[test]
fn natives_leave_nothing_open() {
    strictly(Programs::native(first(), count(300)));
}

#[test]
fn places_counted_from_below_nothing_leave_nothing_open() {
    if !has_card(Engine::Strict) {
        return;
    }
    let ran = dream_base::par::par_map(count(400) as usize, 1, |k| {
        let seed = first() + k as u64;
        let mut c = common::signs::generate(seed);
        elements_fill_words(&mut c.module, c.entry, seed % 4 != 0);
        verify::module(&c.module).unwrap_or_else(|e| panic!("{seed}: {e}\n{}", c.module));
        let before = dream_interp::diff::run(&c.module, c.entry, &c.mem, dream_interp::diff::FUZZ_LIMITS);
        assert!(matches!(before.outcome, dream_interp::Outcome::Returned(_)), "{seed}: {:?}\n{}", before.outcome, c.module);
        let ways: Vec<Way> = [Way::Plain, Way::Optimized].into_iter().filter(|way| can_run(&c, *way)).collect();
        for way in &ways {
            check_native(&c, &|m, f, mem| run_on(Engine::Strict, m, f, mem, *way)).unwrap_or_else(|e| panic!("places {seed} {way:?}: {e}\n{}", c.module));
        }
        ways.len()
    });
    let ran: usize = ran.iter().sum();
    println!("places: {ran} ran");
    assert!(ran > 0);
}

#[test]
fn programs_in_chrome() {
    in_chrome(Programs::new(first(), count(80)), Way::Optimized);
}
#[test]
fn kernels_in_chrome() {
    in_chrome(Programs::kernels(first(), count(40)), Way::Plain);
    in_chrome(Programs::kernels(first(), count(40)), Way::Optimized);
}
const LEFT_ONLY_BY_RETURNS: u64 = 1229011071;
const NEXT_COUNT_HAS_A_READER: u64 = 1420000727;

#[test]
fn functions_in_chrome() {
    if !has_card(Engine::Chrome) {
        return;
    }
    let (mut ran, mut own) = (0, 0);
    for seed in (first()..first() + count(80)).chain([LEFT_ONLY_BY_RETURNS, NEXT_COUNT_HAS_A_READER]) {
        let got = common::functions::in_chrome(seed).unwrap_or_else(|e| panic!("functions {seed}: {e}"));
        ran += got.is_some() as u64;
        own += got.unwrap_or(0);
    }
    println!("{ran} ran, {own} functions");
    assert!(own > 0);
}

fn walks_through_trees(which: Engine) {
    if !has_card(which) {
        return;
    }
    let of = |name: &str, seed: u64, p: common::functions::Program| common::functions::on(which, &p).unwrap_or_else(|e| panic!("{name} {seed}: {e}")).is_some();
    let ran = (first()..first() + count(60)).filter(|seed| of("trees", *seed, common::trees::generate(*seed))).count();
    println!("{ran} ran");
    assert!(ran > 0);
    (0..2).for_each(|seed| assert!(of("names", seed, common::names::read_behind(seed))));
    for seed in first()..first() + count(60) {
        let (c, way) = (common::names::carried(seed), if seed % 2 == 0 { Way::Plain } else { Way::Optimized });
        check_native(&c, &|m, f, mem| run_on(which, m, f, mem, way)).unwrap_or_else(|e| panic!("carried {seed}: {e}"));
    }
}

#[test]
fn walks_through_trees_in_chrome() {
    walks_through_trees(Engine::Chrome);
}

#[test]
fn walks_through_trees_by_vulkan() {
    walks_through_trees(Engine::Vulkan);
}

#[test]
fn walks_through_trees_by_direct() {
    walks_through_trees(Engine::Direct);
}

#[test]
fn walks_through_trees_strictly() {
    walks_through_trees(Engine::Strict);
}

fn floats_between_bounds(which: Engine, each: u64) {
    if !has_card(which) {
        return;
    }
    let next = std::sync::atomic::AtomicU64::new(first());
    std::thread::scope(|s| {
        for _ in 0..3 {
            s.spawn(|| {
                loop {
                    let seed = next.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
                    if seed >= first() + count(each) {
                        return;
                    }
                    let c = common::bounded::generate(seed);
                    verify::module(&c.module).unwrap();
                    for way in [Way::Plain, Way::Optimized] {
                        check_native(&c, &|m, f, mem| run_on(which, m, f, mem, way)).unwrap_or_else(|e| panic!("bounds {seed} {way:?}: {e}\n{}", c.module));
                    }
                }
            });
        }
    });
}

#[test]
fn floats_between_bounds_in_chrome() {
    floats_between_bounds(Engine::Chrome, 300);
}

#[test]
fn floats_between_bounds_by_vulkan() {
    floats_between_bounds(Engine::Vulkan, 300);
}

#[test]
fn floats_between_bounds_by_direct() {
    floats_between_bounds(Engine::Direct, 300);
}

#[test]
fn floats_between_bounds_strictly() {
    floats_between_bounds(Engine::Strict, 300);
}

const NESTED_DEEP: [u64; 5] = [70021, 70524, 1500161, 1500202, 1500346];
const TOO_LONG_FOR_SWIFTSHADER: u64 = 1500202;

#[test]
fn kernels_that_nested_deep_run_in_chrome() {
    for seed in NESTED_DEEP.into_iter().filter(|s| *s != TOO_LONG_FOR_SWIFTSHADER) {
        in_chrome(Programs::kernels(seed, 1), Way::Optimized);
    }
}
#[test]
fn kernels_do_not_nest_deeper_than_browsers_take() {
    const MOST: i32 = 16;
    for seed in NESTED_DEEP {
        let c = fitted(Engine::Chrome, &Programs::kernels(seed, 1).case(seed));
        let ready = common::prepared(&c.module, c.entry, &Target::Vulkan(Vulkan::default()), Way::Optimized).unwrap().ready;
        let Code::Text(text) = ready.write(&common::interface(&ready), "shader", &Target::Text(Tongue::Wgsl)).unwrap() else { unreachable!() };
        let (mut open, mut most) = (0, 0);
        for c in text.chars() {
            open += (c == '{') as i32 - (c == '}') as i32;
            most = most.max(open);
        }
        println!("{seed}: {most} deep");
        assert!(most < MOST, "seed {seed} nests {most} deep");
    }
}
fn most_ways_out(text: &str) -> usize {
    let (mut open, mut most, mut begun) = (vec![], 0, String::new());
    for c in text.chars() {
        let word = begun.trim();
        let is_loop = word.starts_with("loop") || word.starts_with("for (");
        match c {
            '{' => open.push((is_loop, 0)),
            '}' => {
                if let Some((true, ways)) = open.pop() {
                    most = most.max(ways);
                }
            }
            ';' if word == "break" => open.iter_mut().rev().find(|o| o.0).unwrap().1 += 1,
            _ => {}
        }
        if matches!(c, '{' | '}') || c == ';' && !word.starts_with("for (") {
            begun.clear();
        } else {
            begun.push(c);
        }
    }
    most
}
const LEFT_OFTEN: [(bool, u64); 4] = [(true, 1225310106), (true, 1502274), (true, 1502775), (false, 1225310972)];
fn left_often(is_kernel: bool, seed: u64) -> Campaign {
    if is_kernel { Programs::kernels(seed, 1) } else { Programs::new(seed, 1) }
}
#[test]
fn a_loop_is_not_left_at_too_many_places() {
    const MOST: usize = 16;
    for (is_kernel, seed) in LEFT_OFTEN {
        let c = fitted(Engine::Chrome, &left_often(is_kernel, seed).case(seed));
        let ready = common::prepared(&c.module, c.entry, &Target::Vulkan(Vulkan::default()), Way::Optimized).unwrap().ready;
        let Code::Text(text) = ready.write(&common::interface(&ready), "shader", &Target::Text(Tongue::Wgsl)).unwrap() else { unreachable!() };
        let most = most_ways_out(&text);
        println!("{seed}: {most} ways out");
        assert!(most <= MOST, "seed {seed} leaves a loop at {most} places");
    }
}
#[test]
fn programs_whose_loops_were_left_often_run_in_chrome() {
    for (is_kernel, seed) in LEFT_OFTEN {
        in_chrome(left_often(is_kernel, seed), Way::Optimized);
    }
}
#[test]
fn edges_in_chrome() {
    in_chrome(Programs::edges(first(), count(40)), Way::Plain);
}
#[test]
fn natives_in_chrome() {
    in_chrome(Programs::native(first(), count(80)), Way::Optimized);
}

#[test]
fn programs_by_metal() {
    by_metal(Programs::new(first(), count(80)), Way::Optimized);
}
#[test]
fn kernels_by_metal() {
    by_metal(Programs::kernels(first(), count(40)), Way::Optimized);
}
#[test]
fn edges_by_metal() {
    by_metal(Programs::edges(first(), count(40)), Way::Plain);
}
#[test]
fn natives_by_metal() {
    by_metal(Programs::native(first(), count(80)), Way::Optimized);
}

#[test]
fn programs_by_direct() {
    on(Engine::Direct, Programs::new(first(), count(80)), Way::Optimized);
}
#[test]
fn kernels_by_direct() {
    on(Engine::Direct, Programs::kernels(first(), count(40)), Way::Optimized);
}
#[test]
fn edges_by_direct() {
    on(Engine::Direct, Programs::edges(first(), count(40)), Way::Plain);
}
#[test]
fn natives_by_direct() {
    on(Engine::Direct, Programs::native(first(), count(80)), Way::Optimized);
}

#[test]
fn many_programs_are_run() {
    const LOOKS: u64 = 400;
    let share = |campaign: Campaign, way: Way| (0..LOOKS).filter(|seed| runs(&fitted(Engine::Vulkan, &campaign.case(*seed)), way)).count() as u64 * 100 / LOOKS;
    for (name, campaign, least) in [("random", Programs::new(0, 0), 10), ("kernels", Programs::kernels(0, 0), 10), ("edges", Programs::edges(0, 0), 10), ("native", Programs::native(0, 0), 10)] {
        let (plain, opt) = (share(campaign.clone(), Way::Plain), share(campaign, Way::Optimized));
        println!("{name}: {plain}% plain, {opt}% optimized");
        assert!(opt.max(plain) >= least, "{opt}% of the programs of {name} are run");
    }
}

#[test]
#[ignore = "a tool that shows something"]
fn why_programs_are_not_run() {
    let mut reasons = std::collections::BTreeMap::<String, u32>::new();
    for campaign in [Programs::new(0, 0), Programs::native(0, 0)] {
        for seed in 0..400 {
            let c = fitted(Engine::Vulkan, &campaign.case(seed));
            let why = verify::module(&c.module).and_then(|_| common::prepared(&c.module, c.entry, &Target::Vulkan(Vulkan::default()), Way::Optimized).map(|_| ()));
            if let Err(e) = why {
                *reasons.entry(e.chars().take(60).filter(|c| !c.is_ascii_digit()).collect()).or_default() += 1;
            }
        }
    }
    let mut all: Vec<_> = reasons.into_iter().collect();
    all.sort_by_key(|r| std::cmp::Reverse(r.1));
    all.iter().take(30).for_each(|(e, n)| println!("{n} {e:?}"));
}
