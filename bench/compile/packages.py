import random
import sys
from pathlib import Path

M = (1 << 64) - 1
FIRST = "account agent archive asset audit badge batch beacon billing branch bucket budget cable cache cargo catalog channel claim client cluster contract courier credit cursor custom depot digest dock draft driver edge entry event export fabric field filter fleet folder forum frame gateway grant group harbor index invoice item journal kernel label layer ledger lesson letter license limit loan locker lot mailbox manifest market matter member memo merchant message meter metric mirror module notice object offer office option order outlet packet page panel parcel partner patch patrol payment permit phase pilot plan planet player pocket policy portal poster price prism process product profile project proof quota rack radar rate reader record refund region relay rental report request reserve result review ribbon rider route rule salary sample schema scope screen season section sensor series session shelf shift signal site slot socket source stage stamp station status stock storage store stream street studio subject supply survey switch symbol system table target tariff task tax team template tenant terminal ticket timer token topic tower track trade trail transfer transit tray trend trial trip tunnel unit update usage user valve vault vendor venue version vessel visit voucher wagon walker wallet warrant watch window worker yard zone".split()
SECOND = "book box card chain check code core count crew desk drive file flow gate grid guard hand hub key kit lane line link list load lock log map mark mill mode name node note pad park part pass path pipe place point pool port post press queue rail range rank ring road room root row run seal seat set shop sign size span spot stack state step store tab tag team test tool top tree turn type view wall ward way wheel wing work".split()
DOMAINS = "billing catalog shipping people search reports storage network schedule markets media access planning support editor parsing layout tracking exports numbers".split()


def fill(text, **values):
    for key, value in values.items():
        text = text.replace(f"~{key}~", str(value))
    return text


def indent(text, by):
    return "\n".join(" " * by + line if line else line for line in text.split("\n"))


class Names:
    def __init__(self, r):
        self.r = r
        self.taken = set()

    def fresh(self):
        while True:
            words = [self.r.choice(FIRST), self.r.choice(SECOND)]
            while "_".join(words) in self.taken:
                words.insert(1, self.r.choice(SECOND))
            snake = "_".join(words)
            self.taken.add(snake)
            return snake, "".join(w.capitalize() for w in words)


class Rule:
    def __init__(self, name, arity, cost, module):
        self.name, self.arity, self.cost, self.module = name, arity, cost, module


class Module:
    def __init__(self, domain, name, r, names, known):
        self.domain, self.name, self.r, self.names = domain, name, r, names
        self.path = f"{domain}.{name}"
        self.known = known
        self.dream, self.rust, self.python = [], [], []
        self.uses = {}
        self.rules, self.runs, self.types = [], [], []

    def use(self, path, *items):
        self.uses.setdefault(path, set()).update(items)

    def add(self, dream, rust, python):
        self.dream.append(dream.strip("\n"))
        self.rust.append(rust.strip("\n"))
        self.python.append(python.strip("\n"))

    def rule(self, most):
        r = self.r
        near = [x for x in self.rules if x.cost <= most]
        far = [x for x in r.sample(self.known, min(6, len(self.known))) if x.cost <= most]
        choice = r.choice(near) if near and (r.random() < 0.7 or not far) else r.choice(far) if far else None
        if choice and choice.module != self.path:
            self.use(choice.module, choice.name)
        return choice

    def lines(self):
        return sum(text.count("\n") + 2 for text in self.dream)


class Writer:
    def __init__(self, m, budget):
        self.m, self.r = m, m.r
        self.out = [[], [], []]
        self.fresh = 0
        self.cost = 1
        self.weight = 1
        self.budget = budget

    def line(self, depth, dream, rust, python):
        for out, text in zip(self.out, (dream, rust, python)):
            if text is not None:
                out.append("    " * depth + text)

    def name(self):
        words = "value total share limit level offset width score delta price step part left right carry extra bonus floor count slack".split()
        self.fresh += 1
        return f"{self.r.choice(words)}{self.fresh}"

    def expr(self, names, depth):
        r = self.r
        if depth == 0 or r.random() < 0.15:
            if r.random() < 0.75:
                return (r.choice(names),) * 3
            k = r.randrange(1, 5000)
            return str(k), f"{k}u64", str(k)
        kind = r.randrange(12)
        d, u, p = self.expr(names, depth - 1)
        k = r.randrange(2, 60)
        if kind < 4:
            e, v, q = self.expr(names, depth - 1)
            sign, method, op = r.choice([("+%", "wrapping_add", "+"), ("*%", "wrapping_mul", "*"), ("-%", "wrapping_sub", "-")])
            return f"({d} {sign} {e})", f"{u}.{method}({v})", f"(({p} {op} {q}) & M)"
        if kind == 4:
            e, v, q = self.expr(names, depth - 1)
            op = r.choice("^&|")
            return f"({d} {op} {e})", f"({u} {op} {v})", f"({p} {op} {q})"
        if kind < 7:
            return f"({d} % {k})", f"({u} % {k})", f"({p} % {k})"
        if kind == 7:
            return f"({d} >> {k})", f"({u} >> {k})", f"({p} >> {k})"
        if kind == 8:
            e, v, q = self.expr(names, depth - 1)
            f = r.choice(["min", "max"])
            return f"{f}({d}, {e})", f"std::cmp::{f}({u}, {v})", f"{f}({p}, {q})"
        if kind < 11:
            rule = self.m.rule(self.budget // self.weight)
            if rule and self.cost + rule.cost * self.weight <= self.budget:
                self.cost += rule.cost * self.weight
                args = [(d, u, p)] + [self.expr(names, 0) for _ in range(rule.arity - 1)]
                return tuple(f"{rule.name}({', '.join(a[i] for a in args)})" for i in range(3))
        return f"({d} / {k})", f"({u} / {k})", f"({p} // {k})"

    def test(self, names):
        r = self.r
        d, u, p = self.expr(names, 1)
        k = r.randrange(1, 900)
        kind = r.randrange(5)
        if kind < 2:
            op = r.choice(["<", ">", "<=", ">=", "!="])
            return f"{d} % 1000 {op} {k}", f"{u} % 1000 {op} {k}", f"{p} % 1000 {op} {k}"
        if kind == 2:
            return f"({d} & {k % 7 + 1}) == 0", f"({u} & {k % 7 + 1}) == 0", f"({p} & {k % 7 + 1}) == 0"
        a, b = self.test(names), self.test(names)
        op = r.choice(["&&", "||"])
        word = "and" if op == "&&" else "or"
        return f"({a[0]}) {op} ({b[0]})", f"({a[1]}) {op} ({b[1]})", f"({a[2]}) {word} ({b[2]})"

    def block(self, depth, names, changing, count):
        r = self.r
        names = list(names)
        for _ in range(count):
            kind = r.randrange(14)
            target = r.choice(changing)
            if kind < 5:
                name = self.name()
                d, u, p = self.expr(names, 2)
                self.line(depth, f"let {name} = {d}", f"let {name}: u64 = {u};", f"{name} = {p}")
                names.append(name)
            elif kind < 7 or depth > 3:
                d, u, p = self.expr(names, 2)
                self.line(depth, f"{target} = {target} *% 31 +% {d}", f"{target} = {target}.wrapping_mul(31).wrapping_add({u});", f"{target} = ({target} * 31 + {p}) & M")
            elif kind < 11:
                d, u, p = self.test(names)
                self.line(depth, f"if {d} {{", f"if {u} {{", f"if {p}:")
                self.block(depth + 1, names, changing, r.randrange(1, 3))
                while r.random() < 0.25:
                    d, u, p = self.test(names)
                    self.line(depth, f"}} else if {d} {{", f"}} else if {u} {{", f"elif {p}:")
                    self.block(depth + 1, names, changing, 1)
                if r.random() < 0.4:
                    self.line(depth, "} else {", "} else {", "else:")
                    self.block(depth + 1, names, changing, 1)
                self.line(depth, "}", "}", None)
            elif kind == 11 and self.weight < 8:
                times = r.randrange(2, 6)
                name = self.name()
                self.line(depth, f"for {name} in 0..{times}u64 {{", f"for {name} in 0..{times}u64 {{", f"for {name} in range({times}):")
                self.weight *= times
                self.block(depth + 1, names + [name], changing, r.randrange(1, 3))
                self.weight //= times
                self.line(depth, "}", "}", None)
            elif kind == 12 and self.weight < 8:
                name = self.name()
                d, u, p = self.expr(names, 1)
                k = r.randrange(5, 30)
                self.line(depth, f"var {name} = {d} % 5000", f"let mut {name}: u64 = {u} % 5000;", f"{name} = {p} % 5000")
                self.line(depth, f"while {name} > {k} {{", f"while {name} > {k} {{", f"while {name} > {k}:")
                self.weight *= 3
                self.block(depth + 1, names + [name], changing, 1)
                self.weight //= 3
                self.line(depth + 1, f"{name} = {name} / {k}", f"{name} /= {k};", f"{name} = {name} // {k}")
                self.line(depth, "}", "}", None)
            else:
                d, u, p = self.expr(names, 1)
                arms = r.randrange(3, 9)
                name = self.name()
                self.line(depth, f"match {d} % {arms + 2} {{", f"match {u} % {arms + 2} {{", f"{name} = {p} % {arms + 2}")
                word = "if"
                k = 0
                while k < arms:
                    if r.random() < 0.2 and k + 1 < arms:
                        self.line(depth + 1, f"{k} | {k + 1} => {{", f"{k} | {k + 1} => {{", None)
                        self.line(depth, None, None, f"{word} {name} in ({k}, {k + 1}):")
                        k += 2
                    else:
                        self.line(depth + 1, f"{k} => {{", f"{k} => {{", None)
                        self.line(depth, None, None, f"{word} {name} == {k}:")
                        k += 1
                    mark = [len(out) for out in self.out]
                    self.block(depth + 1, names, changing, 1)
                    for at in range(2):
                        self.out[at][mark[at]:] = ["    " + text for text in self.out[at][mark[at]:]]
                    self.line(depth + 1, "}", "}", None)
                    word = "elif"
                e, v, q = self.expr(names, 1)
                self.line(depth + 1, f"_ => {target} = {target} ^ {e}", f"_ => {target} ^= {v},", None)
                self.line(depth, "}", "}", "else:")
                self.line(depth + 1, None, None, f"{target} = {target} ^ {q}")


def rule_name(m):
    verbs = "adjusted allowed balance cost discount estimate fee handling leftover margin missing next_step penalty priority projected remaining rounded score spread surcharge urgency value weight".split()
    return f"{m.r.choice(verbs)}_of_{m.names.fresh()[0]}"


def rules(m, count):
    r = m.r
    for _ in range(count):
        name = rule_name(m)
        arity = r.choice([1, 2, 2, 2, 3])
        params = r.sample("amount base day days first grade kind level parts rate second size stage stock weight".split(), arity)
        w = Writer(m, r.choice([4, 20, 60]))
        size = r.choice([1, 1, 1, 2, 2, 2, 3, 3, 4, 6, 10])
        w.line(1, f"var total = {params[0]}", f"let mut total: u64 = {params[0]};", f"total = {params[0]}")
        w.block(1, params, ["total"], size)
        if not any("total = " in text for text in w.out[0][1:]):
            w.out[0][0] = w.out[0][0].replace("var", "let")
        d, u, p = w.expr(params + ["total"], 1)
        w.line(1, d if d[0] != "(" else d[1:-1], u, f"return {p}")
        public = "pub " if r.random() < 0.4 else ""
        m.add(
            f"{public}fn {name}({', '.join(p + ': u64' for p in params)}) -> u64 {{\n" + "\n".join(w.out[0]) + "\n}",
            f"pub fn {name}({', '.join(p + ': u64' for p in params)}) -> u64 {{\n" + "\n".join(w.out[1]) + "\n}",
            f"def {name}({', '.join(params)}):\n" + "\n".join(w.out[2]))
        rule = Rule(name, arity, w.cost + size, m.path)
        m.rules.append(rule)
        if public:
            m.known.append(rule)


def call(rule, first, second):
    return f"{rule.name}({', '.join([first, second, first][:rule.arity])})"


def records(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.journal", "Journal")
    m.use("core.trouble", "Trouble")
    m.use("core.weigh", "Weigh", "heaviest", "total_weight")
    states = [w.capitalize() + "ed" for w in r.sample("Check Book Pack Load Park Post Pick Mark Seal Lock Stack Scann Count Clear Start Finish Sort Tagg Fold Drain".lower().split(), r.randrange(4, 14))]
    numbers = r.sample("price quota limit depth width height rank stock margin volume".split(), r.randrange(1, 6))
    payload = [r.choice(["", "", "by", "tuple"]) for _ in states]
    payload[0] = ""
    a, b = m.rule(40), m.rule(40)
    count = r.randrange(5, 14)
    size = r.randrange(300, 3000)
    k = [r.randrange(2, 90) for _ in range(6)]
    declare = "\n".join({"": f"    {s}", "by": f"    {s} {{ by: u64 }}", "tuple": f"    {s}(u64)"}[p] for s, p in zip(states, payload))
    marks = [r.randrange(1, 60) for _ in states]
    def arms(form, value):
        out = []
        for i, (s, p) in enumerate(zip(states, payload)):
            head = {"": s, "by": f"{s} {{ by }}", "tuple": f"{s}(held)"}[p]
            out.append(form(i, head, {"": None, "by": "by", "tuple": "held"}[p], value(i)))
        return "\n".join(out)
    def after(i, seed, dream):
        j = (i + 1) % len(states)
        make = {"": "", "by": f" {{ by: {seed} % {marks[j]} }}", "tuple": f"({seed} % {marks[j] + 7})"}[payload[j]]
        return j, states[j] + make
    dream_extra = arms(lambda i, h, v, mark: f"            {h} => {mark if not v else f'{v} % 97 + {mark}'}", lambda i: marks[i])
    rust_extra = arms(lambda i, h, v, mark: f"            {t}State::{h} => {mark if not v else f'{v} % 97 + {mark}'},", lambda i: marks[i])
    plain = lambda i: {"": states[i], "by": f"{states[i]} {{ .. }}", "tuple": f"{states[i]}(_)"}[payload[i]]
    dream_next = "\n".join(f"            {plain(i)} => {after(i, 'by', True)[1]}" for i in range(len(states)))
    rust_next = "\n".join(f"            {t}State::{plain(i)} => {t}State::{after(i, 'by', False)[1]}," for i in range(len(states)))
    next_table = "[" + ", ".join({"": "0", "by": f"by % {marks[(i + 1) % len(states)]}", "tuple": f"by % {marks[(i + 1) % len(states)] + 7}"}[payload[(i + 1) % len(states)]] for i in range(len(states))) + "]"
    text = {"n": n, "t": t, "count": count, "size": size, "first": states[0], "second": states[1], "declare": declare, "a": call(a, "seed", "at") if a else "(seed ^ at)", "b": call(b, "by", "self.amount") if b else "(by ^ self.amount)", "states": len(states)}
    text |= {f"k{i}": x for i, x in enumerate(k)}
    fields_dream = "".join(f"    {x}: u64\n" for x in numbers)
    fields_rust = "".join(f"    pub {x}: u64,\n" for x in numbers)
    makes = [(x, r.randrange(3, 900), r.randrange(2, 64)) for x in numbers]
    make_dream = "".join(f"            {x}: (seed >> {q % 13}) % {p},\n" for x, p, q in makes)
    sums = " +% ".join(f"self.{x}" for x in numbers)
    sums_rust = "".join(f".wrapping_add(self.{x})" for x in numbers)
    second = {"": states[1], "by": f"{states[1]} {{ .. }}", "tuple": f"{states[1]}(_)"}[payload[1]]
    m.add(fill("""
@derive(Eq, Debug)
pub enum ~t~State {
~declare~
}

pub struct ~t~ {
    id: u32
    amount: u64
    state: ~t~State
    name: String
    parts: Vec<u64>
""" + fields_dream + """}

impl Display for ~t~ {
    fn fmt(self, mut out: Fmt) { out.write("~n~ {self.id}: {self.amount} in {self.parts.len} parts") }
}

impl Weigh for ~t~ {
    fn weight(self) -> u64 {
        let extra = match self.state {
""" + dream_extra + """
        }
        self.amount +% extra *% ~k0~ +% self.parts.len as u64 +% """ + sums + """
    }
}

impl ~t~ {
    pub fn new(id: u32, seed: u64) -> ~t~
        needs Alloc
    {
        var parts: Vec<u64> = []
        for at in 0..seed % ~k1~ { parts.push(~a~) }
        ~t~ {
            id,
            amount: seed % ~size~,
            state: ~first~,
            name: "~n~-{id}",
""" + make_dream + """            move parts
        }
    }
    pub fn is_started(self) -> bool {
        self.state is """ + second + """
    }
    fn advance(mut self, by: u64)
        needs Journal
        fails Trouble
    {
        if self.amount > ~size~ { fail Refused(self.amount) }
        self.state = match self.state {
""" + dream_next + """
        }
        if self.parts.pop() is Some(last) { self.amount = (self.amount + last % ~k2~) % ~size~ }
        Journal.note(self.id, ~b~)
    }
}

fn amounts_of_~n~(all: [~t~]) -> Map<u64, u64>
    needs Alloc
{
    var sums: Map<u64, u64> = Map.new()
    for one in all { sums.update(one.amount % 5, 0, |mut sum| sum += one.amount) }
    sums
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    var all: Vec<~t~> = []
    for i in 0..~count~u64 { all.push(~t~.new(i as u32, seed *% ~k3~ +% i *% 7919)) }
    for mut one in mut all { one.advance(seed >> 3)? }
    let started = all.iter().filter(|one| one.is_started()).map(|one| one.amount).sum()
    all.sort_by(|a, b| b.amount.cmp(a.amount).then_with(|| a.id.cmp(b.id)))
    var total = started *% ~k4~ +% total_weight(all)
    let sums = amounts_of_~n~(all)
    for k in 0..5u64 { total = total *% 7 +% (sums.get(k) else { 0 }) }
    if heaviest(all) is Some(at) { total = total ^ all[at].name.len as u64 }
    let shown: String = "{all[0]}"
    total +% shown.len as u64
}
""", **text), fill("""
~mark~[derive(PartialEq, Debug, Clone)]
pub enum ~t~State {
""" + "\n".join(line + "," for line in declare.split("\n")) + """
}

pub struct ~t~ {
    pub id: u32,
    pub amount: u64,
    pub state: ~t~State,
    pub name: String,
    pub parts: Vec<u64>,
""" + fields_rust + """}

impl std::fmt::Display for ~t~ {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "~n~ {}: {} in {} parts", self.id, self.amount, self.parts.len())
    }
}

impl Weigh for ~t~ {
    fn weight(&self) -> u64 {
        let extra = match self.state {
""" + rust_extra + """
        };
        self.amount.wrapping_add(extra * ~k0~).wrapping_add(self.parts.len() as u64)""" + sums_rust + """
    }
}

impl ~t~ {
    pub fn new(id: u32, seed: u64) -> ~t~ {
        let mut parts: Vec<u64> = Vec::new();
        for at in 0..seed % ~k1~ {
            parts.push(~a~);
        }
        ~t~ {
            id,
            amount: seed % ~size~,
            state: ~t~State::~first~,
            name: format!("~n~-{id}"),
""" + make_dream + """            parts,
        }
    }
    pub fn is_started(&self) -> bool {
        matches!(self.state, ~t~State::""" + second + """)
    }
    fn advance(&mut self, by: u64, journal: &mut dyn Journal) -> Result<(), Trouble> {
        if self.amount > ~size~ {
            return Err(Trouble::Refused(self.amount));
        }
        self.state = match self.state {
""" + rust_next + """
        };
        if let Some(last) = self.parts.pop() {
            self.amount = (self.amount + last % ~k2~) % ~size~;
        }
        journal.note(self.id, ~b~);
        Ok(())
    }
}

fn amounts_of_~n~(all: &[~t~]) -> HashMap<u64, u64> {
    let mut sums: HashMap<u64, u64> = HashMap::new();
    for one in all {
        *sums.entry(one.amount % 5).or_insert(0) += one.amount;
    }
    sums
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let mut all: Vec<~t~> = Vec::new();
    for i in 0..~count~u64 {
        all.push(~t~::new(i as u32, seed.wrapping_mul(~k3~).wrapping_add(i * 7919)));
    }
    for one in all.iter_mut() {
        one.advance(seed >> 3, journal)?;
    }
    let started: u64 = all.iter().filter(|one| one.is_started()).map(|one| one.amount).sum();
    all.sort_by(|a, b| b.amount.cmp(&a.amount).then_with(|| a.id.cmp(&b.id)));
    let mut total = started.wrapping_mul(~k4~).wrapping_add(total_weight(&all));
    let sums = amounts_of_~n~(&all);
    for k in 0..5u64 {
        total = total.wrapping_mul(7).wrapping_add(sums.get(&k).copied().unwrap_or(0));
    }
    if let Some(at) = heaviest(&all) {
        total ^= all[at].name.len() as u64;
    }
    let shown = format!("{}", all[0]);
    Ok(total.wrapping_add(shown.len() as u64))
}
""", **text), fill("""
class ~t~:
    def __init__(self, id, seed):
        self.id, self.amount, self.at, self.held = id, seed % ~size~, 0, 0
        self.parts = [~a~ for at in range(seed % ~k1~)]
        self.name = f"~n~-{id}"
""" + "".join(f"        self.{x} = (seed >> {q % 13}) % {p}\n" for x, p, q in makes) + """
    def weight(self):
        extra = """ + str(marks) + """[self.at]
        if """ + str([bool(p) for p in payload]) + """[self.at]:
            extra += self.held % 97
        return (self.amount + extra * ~k0~ + len(self.parts) + """ + " + ".join(f"self.{x}" for x in numbers) + """) & M
    def advance(self, by, journal):
        self.held = """ + next_table + """[self.at]
        self.at = (self.at + 1) % ~states~
        if self.parts:
            self.amount = (self.amount + self.parts.pop() % ~k2~) % ~size~
        journal.note(self.id, ~b~)

def run_~n~(seed, journal):
    all = [~t~(i, (seed * ~k3~ + i * 7919) & M) for i in range(~count~)]
    for one in all:
        one.advance(seed >> 3, journal)
    started = sum(one.amount for one in all if one.at == 1)
    all.sort(key=lambda one: (-one.amount, one.id))
    total = (started * ~k4~ + total_weight(all)) & M
    for k in range(5):
        total = (total * 7 + sum(one.amount for one in all if one.amount % 5 == k)) & M
    total ^= len(all[heaviest(all)].name)
    return (total + len(f"~n~ {all[0].id}: {all[0].amount} in {len(all[0].parts)} parts")) & M
""", **text))
    m.runs.append(f"run_{n}")


def words(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.trouble", "Trouble")
    m.use("core.journal", "Journal")
    size = r.choice([6, 10, 16, 25, 40, 60, 90, 125])
    kinds = []
    for word in r.sample(FIRST, min(size, len(FIRST))):
        kinds.append((word.capitalize() + r.choice(["Word", "Key", "Sign"]), word))
    group = [r.randrange(0, 7) for _ in kinds]
    picked = [r.choice(kinds)[1] if r.random() < 0.7 else r.choice([str(r.randrange(1, 90000)), "unknown_" + r.choice(SECOND), "(", ")", "+"]) for _ in range(r.randrange(8, 40))]
    source = " ".join(picked)
    k = [r.randrange(3, 90) for _ in range(4)]
    text = {"n": n, "t": t, "source": source, "k0": k[0], "k1": k[1], "k2": k[2]}
    by_group = {}
    for (name, _), g in zip(kinds, group):
        by_group.setdefault(g, []).append(name)
    def alternatives(prefix, end):
        out = []
        for g in sorted(by_group):
            line, rows = "", []
            for name in by_group[g]:
                if len(line) > 70:
                    rows.append(line + " |")
                    line = ""
                line += (" | " if line else "") + prefix + name
            rows.append(line)
            out.append("            " + "\n                ".join(rows) + f" => {g + 1}{end}")
        return "\n".join(out)
    m.add(fill("""
@derive(Eq, Debug)
pub enum ~t~Kind {
""" + "\n".join(f"    {name}" for name, _ in kinds) + """
    Number
    Open
    Close
    Plus
    Name
}

pub struct ~t~Token {
    kind: ~t~Kind
    start: u32
    end: u32
}

struct ~t~Reader {
    text: str
    at: usize
}

impl ~t~Kind {
    pub fn text(self) -> str {
        match self {
""" + "\n".join(f'            {name} => "{word}"' for name, word in kinds) + """
            Number => "number"
            Open => "("
            Close => ")"
            Plus => "+"
            Name => "name"
        }
    }
    pub fn of_word(word: str) -> ~t~Kind {
        match word {
""" + "\n".join(f'            "{word}" => {name}' for name, word in kinds) + """
            _ => Name
        }
    }
    pub fn class(self) -> u64 {
        match self {
""" + alternatives("", "") + """
            Number => 11
            Open | Close => 12
            Plus => 13
            Name => 14
        }
    }
}

impl ~t~Reader {
    fn peek(self) -> u8 {
        if self.at < self.text.len { self.text.bytes()[self.at] } else { 0 }
    }
    fn token(mut self) -> Option<~t~Token>
        fails Trouble
    {
        while self.peek() == b' ' { self.at += 1 }
        if self.at >= self.text.len { return None }
        let start = self.at
        let c = self.peek()
        self.at += 1
        let kind: ~t~Kind = match c {
            b'(' => Open
            b')' => Close
            b'+' => Plus
            b'0'..=b'9' => {
                while self.peek().is_digit() { self.at += 1 }
                Number
            }
            b'a'..=b'z' => {
                while self.peek().is_alpha() || self.peek() == b'_' { self.at += 1 }
                ~t~Kind.of_word(self.text[start..self.at])
            }
            _ => fail Broken(Letter)
        }
        Some(~t~Token { kind, start: start as u32, end: self.at as u32 })
    }
}

fn read_~n~(text: str) -> Vec<~t~Token>
    needs Alloc
    fails Trouble
{
    var reader = ~t~Reader { text, at: 0 }
    var out: Vec<~t~Token> = []
    while reader.token()? is Some(token) { out.push(token) }
    out
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    let text = "~source~"
    let tokens = read_~n~(text)?
    var total = seed
    for token in tokens {
        total = total *% ~k0~ +% token.kind.class() *% (token.end - token.start) as u64
        if token.kind == Number {
            let value = text[token.start as usize..token.end as usize].to_u64() else { fail Broken(NotANumber) }
            total = total ^ value
        }
    }
    let known = tokens.iter().filter(|token| !(token.kind is Name | Number)).map(|token| token.kind.text().len).sum()
    Journal.note(~k1~, known as u64)
    let strange = read_~n~("fine then ? not") catch {
        Broken(why) => return total +% why.text().len as u64
        other => fail other
    }
    total +% strange.len as u64
}
""", **text), fill("""
~mark~[derive(PartialEq, Debug, Clone, Copy)]
pub enum ~t~Kind {
""" + "\n".join(f"    {name}," for name, _ in kinds) + """
    Number,
    Open,
    Close,
    Plus,
    Name,
}

pub struct ~t~Token {
    pub kind: ~t~Kind,
    pub start: u32,
    pub end: u32,
}

struct ~t~Reader<'a> {
    text: &'a str,
    at: usize,
}

impl ~t~Kind {
    pub fn text(self) -> &'static str {
        match self {
""" + "\n".join(f'            ~t~Kind::{name} => "{word}",' for name, word in kinds) + """
            ~t~Kind::Number => "number",
            ~t~Kind::Open => "(",
            ~t~Kind::Close => ")",
            ~t~Kind::Plus => "+",
            ~t~Kind::Name => "name",
        }
    }
    pub fn of_word(word: &str) -> ~t~Kind {
        match word {
""" + "\n".join(f'            "{word}" => ~t~Kind::{name},' for name, word in kinds) + """
            _ => ~t~Kind::Name,
        }
    }
    pub fn class(self) -> u64 {
        match self {
""" + alternatives("~t~Kind::", ",") + """
            ~t~Kind::Number => 11,
            ~t~Kind::Open | ~t~Kind::Close => 12,
            ~t~Kind::Plus => 13,
            ~t~Kind::Name => 14,
        }
    }
}

impl<'a> ~t~Reader<'a> {
    fn peek(&self) -> u8 {
        if self.at < self.text.len() { self.text.as_bytes()[self.at] } else { 0 }
    }
    fn token(&mut self) -> Result<Option<~t~Token>, Trouble> {
        while self.peek() == b' ' {
            self.at += 1;
        }
        if self.at >= self.text.len() {
            return Ok(None);
        }
        let start = self.at;
        let c = self.peek();
        self.at += 1;
        let kind = match c {
            b'(' => ~t~Kind::Open,
            b')' => ~t~Kind::Close,
            b'+' => ~t~Kind::Plus,
            b'0'..=b'9' => {
                while self.peek().is_ascii_digit() {
                    self.at += 1;
                }
                ~t~Kind::Number
            }
            b'a'..=b'z' => {
                while self.peek().is_ascii_alphabetic() || self.peek() == b'_' {
                    self.at += 1;
                }
                ~t~Kind::of_word(&self.text[start..self.at])
            }
            _ => return Err(Trouble::Broken(Flaw::Letter)),
        };
        Ok(Some(~t~Token { kind, start: start as u32, end: self.at as u32 }))
    }
}

fn read_~n~(text: &str) -> Result<Vec<~t~Token>, Trouble> {
    let mut reader = ~t~Reader { text, at: 0 };
    let mut out: Vec<~t~Token> = Vec::new();
    while let Some(token) = reader.token()? {
        out.push(token);
    }
    Ok(out)
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let text = "~source~";
    let tokens = read_~n~(text)?;
    let mut total = seed;
    for token in &tokens {
        total = total.wrapping_mul(~k0~).wrapping_add(token.kind.class() * (token.end - token.start) as u64);
        if token.kind == ~t~Kind::Number {
            let Ok(value) = text[token.start as usize..token.end as usize].parse::<u64>() else {
                return Err(Trouble::Broken(Flaw::NotANumber));
            };
            total ^= value;
        }
    }
    let known: usize = tokens.iter().filter(|token| !matches!(token.kind, ~t~Kind::Name | ~t~Kind::Number)).map(|token| token.kind.text().len()).sum();
    journal.note(~k1~, known as u64);
    let strange = match read_~n~("fine then ? not") {
        Ok(strange) => strange,
        Err(Trouble::Broken(why)) => return Ok(total.wrapping_add(why.text().len() as u64)),
        Err(other) => return Err(other),
    };
    Ok(total.wrapping_add(strange.len() as u64))
}
""", **text), fill("""
def run_~n~(seed, journal):
    classes = """ + repr({word: g + 1 for (_, word), g in zip(kinds, group)}) + """
    total, known = seed, 0
    for word in "~source~".split():
        kind = 11 if word.isdigit() else {"(": 12, ")": 12, "+": 13}.get(word) or classes.get(word, 14)
        total = (total * ~k0~ + kind * len(word)) & M
        if kind == 11:
            total ^= int(word)
        elif kind != 14:
            known += len(word)
    journal.note(~k1~, known)
    return (total + len("a letter nobody knows")) & M
""", **text))
    m.runs.append(f"run_{n}")


def machine(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.trouble", "Trouble")
    m.use("core.journal", "Journal")
    calls = []
    for _ in range(r.randrange(1, 8)):
        rule = m.rule(30)
        if rule and rule not in calls:
            calls.append(rule)
    simple = r.sample([("Add", "a +% b", "a.wrapping_add(b)", "a + b"), ("Multiply", "a *% b", "a.wrapping_mul(b)", "a * b"), ("Subtract", "a -% b", "a.wrapping_sub(b)", "a - b"), ("Mix", "(a ^ b) *% 31", "(a ^ b).wrapping_mul(31)", "(a ^ b) * 31"),
                       ("Smaller", "min(a, b)", "std::cmp::min(a, b)", "min(a, b)"), ("Larger", "max(a, b)", "std::cmp::max(a, b)", "max(a, b)"), ("Both", "a & b", "a & b", "a & b"), ("Either", "a | b", "a | b", "a | b"),
                       ("Halve", "(a >> 1) +% b", "(a >> 1).wrapping_add(b)", "(a >> 1) + b"), ("Less", "if a < b { 1 } else { 0 }", "if a < b { 1 } else { 0 }", "int(a < b)"), ("Same", "if a == b { 1 } else { 0 }", "if a == b { 1 } else { 0 }", "int(a == b)")], r.randrange(4, 11))
    code = [("Push", r.randrange(1, 900))]
    for _ in range(r.randrange(6, 40)):
        kind = r.randrange(6)
        if kind < 2:
            code.append(("Push", r.randrange(1, 90000)))
        elif kind == 2:
            code.append(("Load", r.randrange(0, 8)))
        elif kind == 3:
            code.append(("Copy", None))
            code.append(("Store", r.randrange(0, 7)))
        elif kind == 4 and calls:
            code.append((f"Call{r.randrange(len(calls))}", None))
        else:
            code.append((r.choice(simple)[0], None))
    code += [("Count", 7), ("Branch", 1), ("Stop", None)]
    rounds, small = r.randrange(2, 12), r.randrange(3, 90)
    show = lambda prefix, end: "\n".join(f"        {prefix}{name}{'' if value is None else f'({value})'}{end}" for name, value in code)
    text = {"n": n, "t": t, "rounds": rounds, "small": small}
    ops_dream = "\n".join(f"            {name} => {{\n                let b = self.pop()\n                let a = self.pop()\n                self.push({d})?\n            }}" for name, d, _, _ in simple)
    ops_rust = "\n".join(f"                ~t~Op::{name} => {{\n                    let b = self.pop();\n                    let a = self.pop();\n                    self.push({u})?;\n                }}" for name, _, u, _ in simple)
    call_dream = "\n".join(f"            Call{i} => {{\n                let a = self.pop()\n                self.push({call(rule, 'a', 'self.steps')})?\n            }}" for i, rule in enumerate(calls))
    call_rust = "\n".join(f"                ~t~Op::Call{i} => {{\n                    let a = self.pop();\n                    self.push({call(rule, 'a', 'self.steps')})?;\n                }}" for i, rule in enumerate(calls))
    python = "\n".join(f'        elif op == "{name}":\n            b, a = pop(), pop()\n            push(({p}) & M)' for name, _, _, p in simple) + "".join(f'\n        elif op == "Call{i}":\n            push({call(rule, "pop()", "steps") if rule.arity < 3 else f"(lambda a: {call(rule, chr(97), chr(115) + chr(116) + chr(101) + chr(112) + chr(115))})(pop())"})' for i, rule in enumerate(calls))
    m.add(fill("""
@derive(Eq, Debug)
pub enum ~t~Op {
    Push(u64)
    Load(u32)
    Store(u32)
    Copy
    Count(u32)
    Branch(u32)
    Stop
""" + "".join(f"    {name}\n" for name, *_ in simple) + "".join(f"    Call{i}\n" for i in range(len(calls))) + """}

struct ~t~Machine {
    stack: Vec<u64>
    slots: [u64; 8]
    at: usize
    steps: u64
}

impl ~t~Machine {
    fn push(mut self, value: u64)
        needs Alloc
        fails Trouble
    {
        if self.stack.len >= 64 { fail TooDeep { size: self.stack.len } }
        self.stack.push(value)
    }
    fn pop(mut self) -> u64 {
        self.stack.pop() else { ~small~ }
    }
    fn step(mut self, op: ~t~Op) -> bool
        needs Alloc
        fails Trouble
    {
        self.at += 1
        self.steps += 1
        match op {
            Push(value) => self.push(value)?
            Load(slot) => {
                let value = self.slots[slot as usize]
                self.push(value)?
            }
            Store(slot) => {
                let value = self.pop()
                self.slots[slot as usize] = value
            }
            Copy => {
                let value = self.pop()
                self.push(value)?
                self.push(value)?
            }
            Count(slot) => {
                self.slots[slot as usize] += 1
                self.push(if self.slots[slot as usize] < ~rounds~ { 1 } else { 0 })?
            }
            Branch(target) => {
                if self.pop() != 0 { self.at = target as usize }
            }
            Stop => return false
""" + ops_dream + ("\n" + call_dream if calls else "") + """
        }
        true
    }
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    let code: [~t~Op] = [
""" + show("", ",").rstrip(",") + """
    ]
    var machine = ~t~Machine { stack: [seed], slots: [seed % 7; 8], at: 0, steps: 0 }
    machine.slots[7] = 0
    while machine.at < code.len {
        if !machine.step(code[machine.at])? { break }
        if machine.stack.len > 40 { machine.stack.truncate(3) }
    }
    Journal.note(~small~, machine.steps)
    var total = machine.steps
    for value in machine.stack { total = total *% 33 ^ value }
    for value in machine.slots { total = total *% 17 +% value }
    total
}
""", **text), fill("""
~mark~[derive(PartialEq, Debug, Clone, Copy)]
pub enum ~t~Op {
    Push(u64),
    Load(u32),
    Store(u32),
    Copy,
    Count(u32),
    Branch(u32),
    Stop,
""" + "".join(f"    {name},\n" for name, *_ in simple) + "".join(f"    Call{i},\n" for i in range(len(calls))) + """}

struct ~t~Machine {
    stack: Vec<u64>,
    slots: [u64; 8],
    at: usize,
    steps: u64,
}

impl ~t~Machine {
    fn push(&mut self, value: u64) -> Result<(), Trouble> {
        if self.stack.len() >= 64 {
            return Err(Trouble::TooDeep { size: self.stack.len() });
        }
        self.stack.push(value);
        Ok(())
    }
    fn pop(&mut self) -> u64 {
        self.stack.pop().unwrap_or(~small~)
    }
    fn step(&mut self, op: ~t~Op) -> Result<bool, Trouble> {
        self.at += 1;
        self.steps += 1;
        match op {
                ~t~Op::Push(value) => self.push(value)?,
                ~t~Op::Load(slot) => {
                    let value = self.slots[slot as usize];
                    self.push(value)?;
                }
                ~t~Op::Store(slot) => {
                    let value = self.pop();
                    self.slots[slot as usize] = value;
                }
                ~t~Op::Copy => {
                    let value = self.pop();
                    self.push(value)?;
                    self.push(value)?;
                }
                ~t~Op::Count(slot) => {
                    self.slots[slot as usize] += 1;
                    self.push(if self.slots[slot as usize] < ~rounds~ { 1 } else { 0 })?;
                }
                ~t~Op::Branch(target) => {
                    if self.pop() != 0 {
                        self.at = target as usize;
                    }
                }
                ~t~Op::Stop => return Ok(false),
""" + ops_rust + ("\n" + call_rust if calls else "") + """
        }
        Ok(true)
    }
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let code: &[~t~Op] = &[
""" + show("~t~Op::", ",") + """
    ];
    let mut machine = ~t~Machine { stack: vec![seed], slots: [seed % 7; 8], at: 0, steps: 0 };
    machine.slots[7] = 0;
    while machine.at < code.len() {
        if !machine.step(code[machine.at])? {
            break;
        }
        if machine.stack.len() > 40 {
            machine.stack.truncate(3);
        }
    }
    journal.note(~small~, machine.steps);
    let mut total = machine.steps;
    for value in &machine.stack {
        total = total.wrapping_mul(33) ^ value;
    }
    for value in &machine.slots {
        total = total.wrapping_mul(17).wrapping_add(*value);
    }
    Ok(total)
}
""", **text), fill("""
def run_~n~(seed, journal):
    code = """ + repr(code) + """
    stack, slots, at, steps = [seed], [seed % 7] * 7 + [0], 0, 0
    push = stack.append
    pop = lambda: stack.pop() if stack else ~small~
    while at < len(code):
        op, value = code[at]
        at += 1
        steps += 1
        if op == "Push":
            push(value)
        elif op == "Load":
            push(slots[value])
        elif op == "Store":
            slots[value] = pop()
        elif op == "Copy":
            top = pop()
            push(top)
            push(top)
        elif op == "Count":
            slots[value] += 1
            push(int(slots[value] < ~rounds~))
        elif op == "Branch":
            if pop() != 0:
                at = value
        elif op == "Stop":
            break
""" + python + """
        if len(stack) > 40:
            del stack[3:]
    journal.note(~small~, steps)
    total = steps
    for value in stack:
        total = (total * 33 & M) ^ value
    for value in slots:
        total = (total * 17 + value) & M
    return total
""", **text))
    m.runs.append(f"run_{n}")


def formulas(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.trouble", "Trouble")
    m.use("core.journal", "Journal")
    m.use("core.table", "Id", "Table")
    def make(depth):
        if depth == 0 or r.random() < 0.2:
            return r.choice(["x", "y", str(r.randrange(1, 999))])
        return f"({make(depth - 1)} {r.choice('+*^%')} {make(depth - 1)})" if r.random() < 0.7 else f"{make(depth - 1)} {r.choice('+*')} {make(depth - 1)}"
    formula = make(r.randrange(3, 6))
    text = {"n": n, "t": t, "formula": formula, "k": r.randrange(3, 99), "deep": r.randrange(20, 60)}
    m.add(fill("""
enum ~t~Node {
    Number(u64)
    X
    Y
    Binary { op: u8, left: Id<~t~Node>, right: Id<~t~Node> }
}

struct ~t~Parser {
    text: str
    at: usize
    depth: usize
    nodes: Table<~t~Node>
}

impl ~t~Parser {
    fn next(mut self) -> u8 {
        while self.at < self.text.len && self.text.bytes()[self.at] == b' ' { self.at += 1 }
        if self.at < self.text.len { self.text.bytes()[self.at] } else { 0 }
    }
    fn strength(op: u8) -> u32 {
        match op {
            b'^' => 1
            b'+' => 2
            b'*' | b'%' => 3
            _ => 0
        }
    }
    fn atom(mut self) -> Id<~t~Node>
        needs Alloc
        fails Trouble
    {
        let c = self.next()
        let start = self.at
        self.at += 1
        match c {
            b'(' => {
                let inner = self.formula(1)?
                if self.next() != b')' { fail Missing { what: b')' as u64 } }
                self.at += 1
                inner
            }
            b'x' => self.nodes.add(X)
            b'y' => self.nodes.add(Y)
            b'0'..=b'9' => {
                while self.at < self.text.len && self.text.bytes()[self.at].is_digit() { self.at += 1 }
                let value = self.text[start..self.at].to_u64() else { fail Broken(NotANumber) }
                self.nodes.add(Number(value))
            }
            _ => fail Missing { what: c as u64 }
        }
    }
    fn formula(mut self, least: u32) -> Id<~t~Node>
        needs Alloc
        fails Trouble
    {
        self.depth += 1
        if self.depth > ~deep~ { fail TooDeep { size: self.depth } }
        var left = self.atom()?
        loop {
            let op = self.next()
            let strength = ~t~Parser.strength(op)
            if strength < least || strength == 0 { break }
            self.at += 1
            let right = self.formula(strength + 1)?
            left = self.nodes.add(Binary { op, left, right })
        }
        self.depth -= 1
        left
    }
}

fn value_of_~n~(nodes: Table<~t~Node>, id: Id<~t~Node>, x: u64, y: u64) -> u64 {
    match nodes.at(id) {
        Number(value) => value
        X => x
        Y => y
        Binary { op, left, right } => {
            let a = value_of_~n~(nodes, left, x, y)
            let b = value_of_~n~(nodes, right, x, y)
            match op {
                b'+' => a +% b
                b'*' => a *% b
                b'^' => a ^ b
                _ => if b == 0 { a } else { a % b }
            }
        }
    }
}

fn write_~n~(nodes: Table<~t~Node>, id: Id<~t~Node>, mut out: String)
    needs Alloc
{
    match nodes.at(id) {
        Number(value) => out.push_str("{value}")
        X => out.push('x')
        Y => out.push('y')
        Binary { op, left, right } => {
            out.push('[')
            write_~n~(nodes, left, mut out)
            out.push(op as char)
            write_~n~(nodes, right, mut out)
            out.push(']')
        }
    }
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    var parser = ~t~Parser { text: "~formula~", at: 0, depth: 0, nodes: Table.new() }
    let top = parser.formula(1)?
    var shown = String.new()
    write_~n~(parser.nodes, top, mut shown)
    var total = shown.len as u64
    for y in 1..4u64 { total = total *% ~k~ +% value_of_~n~(parser.nodes, top, seed, y) }
    Journal.note(~k~, total % 1000)
    total
}
""", **text), fill("""
enum ~t~Node {
    Number(u64),
    X,
    Y,
    Binary { op: u8, left: Id<~t~Node>, right: Id<~t~Node> },
}

struct ~t~Parser<'a> {
    text: &'a str,
    at: usize,
    depth: usize,
    nodes: Table<~t~Node>,
}

impl<'a> ~t~Parser<'a> {
    fn next(&mut self) -> u8 {
        while self.at < self.text.len() && self.text.as_bytes()[self.at] == b' ' {
            self.at += 1;
        }
        if self.at < self.text.len() { self.text.as_bytes()[self.at] } else { 0 }
    }
    fn strength(op: u8) -> u32 {
        match op {
            b'^' => 1,
            b'+' => 2,
            b'*' | b'%' => 3,
            _ => 0,
        }
    }
    fn atom(&mut self) -> Result<Id<~t~Node>, Trouble> {
        let c = self.next();
        let start = self.at;
        self.at += 1;
        Ok(match c {
            b'(' => {
                let inner = self.formula(1)?;
                if self.next() != b')' {
                    return Err(Trouble::Missing { what: b')' as u64 });
                }
                self.at += 1;
                inner
            }
            b'x' => self.nodes.add(~t~Node::X),
            b'y' => self.nodes.add(~t~Node::Y),
            b'0'..=b'9' => {
                while self.at < self.text.len() && self.text.as_bytes()[self.at].is_ascii_digit() {
                    self.at += 1;
                }
                let Ok(value) = self.text[start..self.at].parse::<u64>() else {
                    return Err(Trouble::Broken(Flaw::NotANumber));
                };
                self.nodes.add(~t~Node::Number(value))
            }
            _ => return Err(Trouble::Missing { what: c as u64 }),
        })
    }
    fn formula(&mut self, least: u32) -> Result<Id<~t~Node>, Trouble> {
        self.depth += 1;
        if self.depth > ~deep~ {
            return Err(Trouble::TooDeep { size: self.depth });
        }
        let mut left = self.atom()?;
        loop {
            let op = self.next();
            let strength = ~t~Parser::strength(op);
            if strength < least || strength == 0 {
                break;
            }
            self.at += 1;
            let right = self.formula(strength + 1)?;
            left = self.nodes.add(~t~Node::Binary { op, left, right });
        }
        self.depth -= 1;
        Ok(left)
    }
}

fn value_of_~n~(nodes: &Table<~t~Node>, id: Id<~t~Node>, x: u64, y: u64) -> u64 {
    match nodes.at(id) {
        ~t~Node::Number(value) => *value,
        ~t~Node::X => x,
        ~t~Node::Y => y,
        ~t~Node::Binary { op, left, right } => {
            let a = value_of_~n~(nodes, *left, x, y);
            let b = value_of_~n~(nodes, *right, x, y);
            match *op {
                b'+' => a.wrapping_add(b),
                b'*' => a.wrapping_mul(b),
                b'^' => a ^ b,
                _ => if b == 0 { a } else { a % b },
            }
        }
    }
}

fn write_~n~(nodes: &Table<~t~Node>, id: Id<~t~Node>, out: &mut String) {
    match nodes.at(id) {
        ~t~Node::Number(value) => out.push_str(&format!("{value}")),
        ~t~Node::X => out.push('x'),
        ~t~Node::Y => out.push('y'),
        ~t~Node::Binary { op, left, right } => {
            out.push('[');
            write_~n~(nodes, *left, out);
            out.push(*op as char);
            write_~n~(nodes, *right, out);
            out.push(']');
        }
    }
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let mut parser = ~t~Parser { text: "~formula~", at: 0, depth: 0, nodes: Table::new() };
    let top = parser.formula(1)?;
    let mut shown = String::new();
    write_~n~(&parser.nodes, top, &mut shown);
    let mut total = shown.len() as u64;
    for y in 1..4u64 {
        total = total.wrapping_mul(~k~).wrapping_add(value_of_~n~(&parser.nodes, top, seed, y));
    }
    journal.note(~k~, total % 1000);
    Ok(total)
}
""", **text), fill("""
def run_~n~(seed, journal):
    tokens = re.findall(r"\\d+|\\S", "~formula~")
    strengths = {"^": 1, "+": 2, "*": 3, "%": 3}
    def formula(least):
        token = tokens.pop(0)
        if token == "(":
            left = formula(1)
            tokens.pop(0)
        else:
            left = token
        while tokens and strengths.get(tokens[0], 0) >= least:
            op = tokens.pop(0)
            left = (op, left, formula(strengths[op] + 1))
        return left
    def value(node, y):
        if isinstance(node, str):
            return seed if node == "x" else y if node == "y" else int(node)
        a, b = value(node[1], y), value(node[2], y)
        return {"+": a + b & M, "*": a * b & M, "^": a ^ b, "%": a % b if b else a}[node[0]]
    length = lambda node: len(node) if isinstance(node, str) else 3 + length(node[1]) + length(node[2])
    top = formula(1)
    total = length(top)
    for y in range(1, 4):
        total = (total * ~k~ + value(top, y)) & M
    journal.note(~k~, total % 1000)
    return total
""", **text))
    m.runs.append(f"run_{n}")


def codec(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.trouble", "Trouble")
    m.use("core.journal", "Journal")
    m.use("core.mixing", "mix_bytes")
    fields = [(name, r.choice([1, 2, 4, 8]), r.randrange(2, 30)) for name in r.sample("kind flags length checksum version origin target start end count parent child first last owner epoch".split(), r.randrange(3, 14))]
    types = {1: "u8", 2: "u16", 4: "u32", 8: "u64"}
    text = {"n": n, "t": t, "magic": r.randrange(1, 200), "k": r.randrange(3, 99), "count": r.randrange(3, 12), "size": sum(size for _, size, _ in fields) + 1}
    m.add(fill("""
@derive(Eq, Debug)
pub struct ~t~Header {
""" + "\n".join(f"    {name}: {types[size]}" for name, size, _ in fields) + """
}

fn put_~n~(mut out: Vec<u8>, value: u64, size: u32)
    needs Alloc
{
    for i in 0..size { out.push((value >> (i * 8)) as u8) }
}

fn take_~n~(bytes: [u8], mut at: usize, size: usize) -> u64
    fails Trouble
{
    if bytes.len - at < size { fail Missing { what: at as u64 } }
    var value = 0u64
    for i in 0..size { value = value | (bytes[at + i] as u64) << (i as u32 * 8) }
    at += size
    value
}

impl ~t~Header {
    pub fn of_seed(seed: u64) -> ~t~Header {
        ~t~Header {
""" + ",\n".join(f"            {name}: (seed >> {shift}) as {types[size]}" for name, size, shift in fields) + """
        }
    }
    pub fn encode(self, mut out: Vec<u8>)
        needs Alloc
    {
        out.push(~magic~)
""" + "\n".join(f"        put_~n~(mut out, self.{name} as u64, {size})" for name, size, _ in fields) + """
    }
    pub fn decode(bytes: [u8], mut at: usize) -> ~t~Header
        fails Trouble
    {
        if at >= bytes.len || bytes[at] != ~magic~ { fail Broken(NoStart) }
        at += 1
        ~t~Header {
""" + ",\n".join(f"            {name}: take_~n~(bytes, mut at, {size})? as {types[size]}" for name, size, _ in fields) + """
        }
    }
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    var bytes: Vec<u8> = Vec.with_capacity(~count~ * ~size~)
    for i in 0..~count~u64 { ~t~Header.of_seed(seed *% ~k~ +% i).encode(mut bytes) }
    var at = 0usize
    var count = 0u64
    while at < bytes.len {
        let header = ~t~Header.decode(bytes, mut at)?
        if header != ~t~Header.of_seed(seed *% ~k~ +% count) { fail Refused(count) }
        count += 1
    }
    var short = 1usize
    let cut = take_~n~(bytes[..5], mut short, 8) catch {
        Missing { what } => what + 100
        _ => 0
    }
    Journal.note(~k~, count)
    mix_bytes(bytes) +% count *% cut
}
""", **text), fill("""
~mark~[derive(PartialEq, Debug)]
pub struct ~t~Header {
""" + "\n".join(f"    pub {name}: {types[size]}," for name, size, _ in fields) + """
}

fn put_~n~(out: &mut Vec<u8>, value: u64, size: u32) {
    for i in 0..size {
        out.push((value >> (i * 8)) as u8);
    }
}

fn take_~n~(bytes: &[u8], at: &mut usize, size: usize) -> Result<u64, Trouble> {
    if bytes.len() - *at < size {
        return Err(Trouble::Missing { what: *at as u64 });
    }
    let mut value = 0u64;
    for i in 0..size {
        value |= (bytes[*at + i] as u64) << (i as u32 * 8);
    }
    *at += size;
    Ok(value)
}

impl ~t~Header {
    pub fn of_seed(seed: u64) -> ~t~Header {
        ~t~Header {
""" + "\n".join(f"            {name}: (seed >> {shift}) as {types[size]}," for name, size, shift in fields) + """
        }
    }
    pub fn encode(&self, out: &mut Vec<u8>) {
        out.push(~magic~);
""" + "\n".join(f"        put_~n~(out, self.{name} as u64, {size});" for name, size, _ in fields) + """
    }
    pub fn decode(bytes: &[u8], at: &mut usize) -> Result<~t~Header, Trouble> {
        if *at >= bytes.len() || bytes[*at] != ~magic~ {
            return Err(Trouble::Broken(Flaw::NoStart));
        }
        *at += 1;
        Ok(~t~Header {
""" + "\n".join(f"            {name}: take_~n~(bytes, at, {size})? as {types[size]}," for name, size, _ in fields) + """
        })
    }
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let mut bytes: Vec<u8> = Vec::with_capacity(~count~ * ~size~);
    for i in 0..~count~u64 {
        ~t~Header::of_seed(seed.wrapping_mul(~k~).wrapping_add(i)).encode(&mut bytes);
    }
    let mut at = 0usize;
    let mut count = 0u64;
    while at < bytes.len() {
        let header = ~t~Header::decode(&bytes, &mut at)?;
        if header != ~t~Header::of_seed(seed.wrapping_mul(~k~).wrapping_add(count)) {
            return Err(Trouble::Refused(count));
        }
        count += 1;
    }
    let mut short = 1usize;
    let cut = match take_~n~(&bytes[..5], &mut short, 8) {
        Ok(value) => value,
        Err(Trouble::Missing { what }) => what + 100,
        Err(_) => 0,
    };
    journal.note(~k~, count);
    Ok(mix_bytes(&bytes).wrapping_add(count.wrapping_mul(cut)))
}
""", **text), fill("""
def run_~n~(seed, journal):
    out = b""
    for i in range(~count~):
        one = (seed * ~k~ + i) & M
        out += bytes([~magic~]) + b"".join(((one >> shift) & ((1 << size * 8) - 1)).to_bytes(size, "little") for size, shift in """ + repr([(s, k) for _, s, k in fields]) + """)
    journal.note(~k~, ~count~)
    return (mix_bytes(out) + ~count~ * 101) & M
""", **text))
    m.runs.append(f"run_{n}")


def graphs(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.journal", "Journal")
    m.use("core.trouble", "Trouble")
    m.use("std.collections", "Deque")
    w = m.rule(20)
    text = {"n": n, "t": t, "size": r.randrange(8, 40), "k": r.randrange(3, 90), "links": r.randrange(1, 4), "w": call(w, "from as u64", "to as u64") if w else "(from as u64 ^ to as u64)", "p": call(w, "at", "to") if w else "(at ^ to)"}
    m.add(fill("""
struct ~t~Edge {
    to: u32
    weight: u64
}

pub struct ~t~Graph {
    edges: Vec<Vec<~t~Edge>>
    names: Map<String, u32>
}

impl ~t~Graph {
    pub fn new() -> ~t~Graph {
        ~t~Graph { edges: [], names: Map.new() }
    }
    fn node(mut self, name: str) -> u32
        needs Alloc
    {
        if self.names.get(name) is Some(found) { return found }
        let id = self.edges.len as u32
        self.edges.push([])
        self.names.insert(name.to_string(), id)
        id
    }
    fn link(mut self, from: u32, to: u32)
        needs Alloc
        fails Trouble
    {
        if from as usize >= self.edges.len { fail Missing { what: from as u64 } }
        self.edges[from as usize].push(~t~Edge { to, weight: ~w~ % 100 })
    }
    pub fn distances(self, start: u32) -> Vec<Option<u32>>
        needs Alloc
    {
        var seen: Vec<Option<u32>> = [None; self.edges.len]
        var open: Deque<u32> = Deque.new()
        seen[start as usize] = Some(0)
        open.push_back(start)
        while open.pop_front() is Some(at) {
            let far = seen[at as usize] else { 0 }
            for edge in self.edges[at as usize] {
                if seen[edge.to as usize] is None {
                    seen[edge.to as usize] = Some(far + 1)
                    open.push_back(edge.to)
                }
            }
        }
        seen
    }
    pub fn weight(self) -> u64 {
        self.edges.iter().map(|edges| edges.iter().map(|edge| edge.weight).sum()).sum()
    }
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    var graph = ~t~Graph.new()
    for i in 0..~size~u64 { graph.node("~n~{i}") }
    for i in 0..~size~u64 {
        for j in 1..=~links~u64 {
            let to = graph.node("~n~{(i *% ~k~ +% seed % 1000 +% j *% j) % ~size~}")
            graph.link(i as u32, to)?
        }
    }
    let far = graph.distances((seed % ~size~) as u32)
    let reached = far.iter().filter(|one| one.is_some()).count()
    let deepest = far.iter().filter_map(|one| one).max() else { 0 }
    Journal.note(deepest, reached as u64)
    graph.weight() *% 1000 +% reached as u64 *% 100 +% deepest as u64
}
""", **text), fill("""
struct ~t~Edge {
    to: u32,
    weight: u64,
}

pub struct ~t~Graph {
    edges: Vec<Vec<~t~Edge>>,
    names: HashMap<String, u32>,
}

impl ~t~Graph {
    pub fn new() -> ~t~Graph {
        ~t~Graph { edges: Vec::new(), names: HashMap::new() }
    }
    fn node(&mut self, name: &str) -> u32 {
        if let Some(found) = self.names.get(name) {
            return *found;
        }
        let id = self.edges.len() as u32;
        self.edges.push(Vec::new());
        self.names.insert(name.to_string(), id);
        id
    }
    fn link(&mut self, from: u32, to: u32) -> Result<(), Trouble> {
        if from as usize >= self.edges.len() {
            return Err(Trouble::Missing { what: from as u64 });
        }
        self.edges[from as usize].push(~t~Edge { to, weight: ~w~ % 100 });
        Ok(())
    }
    pub fn distances(&self, start: u32) -> Vec<Option<u32>> {
        let mut seen: Vec<Option<u32>> = vec![None; self.edges.len()];
        let mut open: VecDeque<u32> = VecDeque::new();
        seen[start as usize] = Some(0);
        open.push_back(start);
        while let Some(at) = open.pop_front() {
            let far = seen[at as usize].unwrap_or(0);
            for edge in &self.edges[at as usize] {
                if seen[edge.to as usize].is_none() {
                    seen[edge.to as usize] = Some(far + 1);
                    open.push_back(edge.to);
                }
            }
        }
        seen
    }
    pub fn weight(&self) -> u64 {
        self.edges.iter().map(|edges| edges.iter().map(|edge| edge.weight).sum::<u64>()).sum()
    }
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let mut graph = ~t~Graph::new();
    for i in 0..~size~u64 {
        graph.node(&format!("~n~{i}"));
    }
    for i in 0..~size~u64 {
        for j in 1..=~links~u64 {
            let to = graph.node(&format!("~n~{}", (i * ~k~ + seed % 1000 + j * j) % ~size~));
            graph.link(i as u32, to)?;
        }
    }
    let far = graph.distances((seed % ~size~) as u32);
    let reached = far.iter().filter(|one| one.is_some()).count();
    let deepest = far.iter().filter_map(|one| *one).max().unwrap_or(0);
    journal.note(deepest, reached as u64);
    Ok(graph.weight().wrapping_mul(1000).wrapping_add(reached as u64 * 100).wrapping_add(deepest as u64))
}
""", **text), fill("""
def run_~n~(seed, journal):
    links = [[(i * ~k~ + seed % 1000 + j * j) % ~size~ for j in range(1, ~links~ + 1)] for i in range(~size~)]
    weight = sum(~p~ % 100 for at in range(~size~) for to in links[at])
    far = {seed % ~size~: 0}
    open = [seed % ~size~]
    for at in open:
        for to in links[at]:
            if to not in far:
                far[to] = far[at] + 1
                open.append(to)
    deepest = max(far.values())
    journal.note(deepest, len(far))
    return (weight * 1000 + len(far) * 100 + deepest) & M
""", **text))
    m.runs.append(f"run_{n}")


def settings(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.trouble", "Trouble")
    m.use("core.journal", "Journal")
    keys = r.sample(FIRST, r.randrange(4, 26))
    kinds = [r.choice(["number", "flag", "text"]) for _ in keys]
    keys = [f"{key}_{r.choice(SECOND)}" for key in keys]
    starts = [r.randrange(0, 900) if kind == "number" else r.random() < 0.5 if kind == "flag" else r.choice(FIRST) for kind in kinds]
    given = []
    for _ in range(r.randrange(3, 14)):
        i = r.randrange(len(keys))
        given.append((i, r.randrange(1, 9999) if kinds[i] == "number" else r.random() < 0.5 if kinds[i] == "flag" else r.choice(SECOND)))
    lines = [f"{keys[i]}={'on' if v is True else 'off' if v is False else v}" for i, v in given]
    bad = r.choice(["strange=1", f"{keys[0]}", "=", "even=more=signs"])
    last = dict(zip(range(len(keys)), starts)) | dict(given)
    limit = r.randrange(1000, 9000)
    text = {"n": n, "t": t, "lines": "\\n".join(lines), "bad": bad, "limit": limit, "k": r.randrange(3, 99)}
    show = lambda v: ("true" if v else "false") if isinstance(v, bool) else str(v) if isinstance(v, int) else f'"{v}"'
    types = {"number": "u64", "flag": "bool", "text": "String"}
    dream_sum = {"number": "total = total *% 31 +% options.~key~", "flag": "if options.~key~ { total = total ^ ~i~ }", "text": "total = total *% 7 +% options.~key~.len as u64"}
    rust_sum = {"number": "total = total.wrapping_mul(31).wrapping_add(options.~key~);", "flag": "if options.~key~ {\n        total ^= ~i~;\n    }", "text": "total = total.wrapping_mul(7).wrapping_add(options.~key~.len() as u64);"}
    python = []
    for i, kind in enumerate(kinds):
        if kind == "number":
            python.append(f"    total = (total * 31 + {last[i]}) & M")
        elif kind == "text":
            python.append(f"    total = (total * 7 + {len(last[i])}) & M")
        elif last[i]:
            python.append(f"    total ^= {i + 1}")
    m.add(fill("""
pub struct ~t~Options {
""" + "\n".join(f"    {key}: {types[kind]} = {show(start)}" for key, kind, start in zip(keys, kinds, starts)).replace(": String", ": str") + """
}

enum ~t~Mistake {
    Unknown(str)
    NoValue { line: usize }
    BadNumber { key: str, value: str }
    BadFlag(str)
}

impl Display for ~t~Mistake {
    fn fmt(self, mut out: Fmt) {
        match self {
            Unknown(key) => out.write("nobody knows {key:?}")
            NoValue { line } => out.write("line {line} has no value")
            BadNumber { key, value } => out.write("{key} is a number, not {value:?}")
            BadFlag(value) => out.write("a flag is on or off, not {value:?}")
        }
    }
}

fn number_~n~(key: str, value: str) -> u64
    fails ~t~Mistake
{
    value.to_u64() else { fail BadNumber { key, value } }
}

fn flag_~n~(value: str) -> bool
    fails ~t~Mistake
{
    match value {
        "on" | "yes" | "true" => true
        "off" | "no" | "false" => false
        _ => fail BadFlag(value)
    }
}

pub fn read_~n~(text: str) -> ~t~Options
    needs Alloc
    fails ~t~Mistake
{
    var options = ~t~Options {}
    var number = 0usize
    for line in text.lines() {
        number += 1
        let (key, value) = line.split_once('=') else { fail NoValue { line: number } }
        match key {
""" + "\n".join({"number": f'            "{key}" => options.{key} = number_~n~(key, value)?', "flag": f'            "{key}" => options.{key} = flag_~n~(value)?', "text": f'            "{key}" => options.{key} = value'}[kind] for key, kind in zip(keys, kinds)) + """
            _ => fail Unknown(key)
        }
    }
    options
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    let options = read_~n~("~lines~") catch { _ => fail Broken(Settings) }
    var total = seed
""" + "\n".join("    " + fill(dream_sum[kind], key=key, i=i + 1) for i, (key, kind) in enumerate(zip(keys, kinds))) + """
    let wrong = read_~n~("~bad~")
    match try wrong {
        Ok(_) => fail Broken(Taken)
        Err(e) => {
            let shown: String = "{e}"
            total = total *% ~k~ +% shown.len as u64
        }
    }
    if total % ~limit~ == 0 { fail Refused(total) }
    Journal.note(~k~, total % ~limit~)
    total
}
""", **text).replace("""    let wrong = read_""", """    match try read_""").replace("""\")
    match try wrong {""", """\") {"""), fill("""
pub struct ~t~Options {
""" + "\n".join(f"    pub {key}: {types[kind]}," for key, kind in zip(keys, kinds)) + """
}

impl Default for ~t~Options {
    fn default() -> ~t~Options {
        ~t~Options {
""" + "\n".join(f"            {key}: {show(start)}{'.to_string()' if kind == 'text' else ''}," for key, kind, start in zip(keys, kinds, starts)) + """
        }
    }
}

enum ~t~Mistake<'a> {
    Unknown(&'a str),
    NoValue { line: usize },
    BadNumber { key: &'a str, value: &'a str },
    BadFlag(&'a str),
}

impl std::fmt::Display for ~t~Mistake<'_> {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            ~t~Mistake::Unknown(key) => write!(out, "nobody knows {key:?}"),
            ~t~Mistake::NoValue { line } => write!(out, "line {line} has no value"),
            ~t~Mistake::BadNumber { key, value } => write!(out, "{key} is a number, not {value:?}"),
            ~t~Mistake::BadFlag(value) => write!(out, "a flag is on or off, not {value:?}"),
        }
    }
}

fn number_~n~<'a>(key: &'a str, value: &'a str) -> Result<u64, ~t~Mistake<'a>> {
    value.parse().map_err(|_| ~t~Mistake::BadNumber { key, value })
}

fn flag_~n~(value: &str) -> Result<bool, ~t~Mistake<'_>> {
    match value {
        "on" | "yes" | "true" => Ok(true),
        "off" | "no" | "false" => Ok(false),
        _ => Err(~t~Mistake::BadFlag(value)),
    }
}

fn read_~n~(text: &str) -> Result<~t~Options, ~t~Mistake<'_>> {
    let mut options = ~t~Options::default();
    let mut number = 0usize;
    for line in text.lines() {
        number += 1;
        let Some((key, value)) = line.split_once('=') else {
            return Err(~t~Mistake::NoValue { line: number });
        };
        match key {
""" + "\n".join({"number": f'            "{key}" => options.{key} = number_~n~(key, value)?,', "flag": f'            "{key}" => options.{key} = flag_~n~(value)?,', "text": f'            "{key}" => options.{key} = value.to_string(),'}[kind] for key, kind in zip(keys, kinds)) + """
            _ => return Err(~t~Mistake::Unknown(key)),
        }
    }
    Ok(options)
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let Ok(options) = read_~n~("~lines~") else {
        return Err(Trouble::Broken(Flaw::Settings));
    };
    let mut total = seed;
""" + "\n".join("    " + fill(rust_sum[kind], key=key, i=i + 1) for i, (key, kind) in enumerate(zip(keys, kinds))) + """
    match read_~n~("~bad~") {
        Ok(_) => return Err(Trouble::Broken(Flaw::Taken)),
        Err(e) => {
            let shown = format!("{e}");
            total = total.wrapping_mul(~k~).wrapping_add(shown.len() as u64);
        }
    }
    if total % ~limit~ == 0 {
        return Err(Trouble::Refused(total));
    }
    journal.note(~k~, total % ~limit~);
    Ok(total)
}
""", **text), fill("""
def run_~n~(seed, journal):
    total = seed
""" + "\n".join(python) + """
    total = (total * ~k~ + """ + str(len("line 1 has no value") if "=" not in bad else len('nobody knows ""') + len(bad.split("=")[0])) + """) & M
    journal.note(~k~, total % ~limit~)
    return total
""", **text))
    m.runs.append(f"run_{n}")


def services(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.journal", "Journal")
    m.use("core.trouble", "Trouble")
    a = m.rule(40)
    text = {"n": n, "t": t, "count": r.randrange(5, 30), "k": r.randrange(3, 90), "most": r.randrange(3, 20), "room": r.randrange(5, 60), "a": call(a, "value", "key") if a else "(value ^ key)"}
    m.add(fill("""
pub service ~t~Store {
    fn put(key: u64, value: u64)
        fails Trouble
    fn find(key: u64) -> Option<u64>
    fn size() -> usize
}

pub struct ~t~Memory {
    held: Map<u64, u64>
    room: usize
}

impl ~t~Store for ~t~Memory {
    fn put(mut self, key: u64, value: u64)
        needs Alloc
        fails Trouble
    {
        if self.held.len >= self.room && !self.held.contains(key) { fail Refused(key) }
        self.held.insert(key, value)
    }
    fn find(self, key: u64) -> Option<u64> { self.held.get(key) }
    fn size(self) -> usize { self.held.len }
}

pub struct ~t~Short {
    keys: [u64; ~most~] = [0; ~most~]
    values: [u64; ~most~] = [0; ~most~]
    next: usize = 0
}

impl ~t~Store for ~t~Short {
    fn put(mut self, key: u64, value: u64)
        fails Trouble
    {
        let at = self.next % ~most~
        self.keys[at] = key
        self.values[at] = value
        self.next += 1
    }
    fn find(self, key: u64) -> Option<u64> {
        for i in 0..min(self.next, ~most~) {
            if self.keys[i] == key { return Some(self.values[i]) }
        }
        None
    }
    fn size(self) -> usize { min(self.next, ~most~) }
}

fn keep_~n~(key: u64, value: u64)
    needs ~t~Store
    fails Trouble
{
    let before = ~t~Store.find(key) else { 0 }
    ~t~Store.put(key, before +% ~a~)?
}

fn work_~n~(seed: u64) -> u64
    needs ~t~Store
{
    var refused = 0u64
    for i in 0..~count~u64 {
        keep_~n~((seed +% i *% ~k~) % 50, seed ^ i) catch {
            Refused(key) => refused += key + 1
            _ => refused += 1000
        }
    }
    var total = refused
    for key in 0..50u64 {
        if ~t~Store.find(key) is Some(value) { total = total *% 31 +% value }
    }
    total +% ~t~Store.size() as u64
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    var total = 0u64
    {
        provide ~t~Store = ~t~Memory { held: Map.new(), room: ~room~ }
        total = work_~n~(seed)
    }
    {
        provide ~t~Store = ~t~Short {}
        total = total *% 3 +% work_~n~(seed)
    }
    Journal.note(~k~, total % 4096)
    total
}
""", **text), fill("""
pub trait ~t~Store {
    fn put(&mut self, key: u64, value: u64) -> Result<(), Trouble>;
    fn find(&self, key: u64) -> Option<u64>;
    fn size(&self) -> usize;
}

pub struct ~t~Memory {
    held: HashMap<u64, u64>,
    room: usize,
}

impl ~t~Store for ~t~Memory {
    fn put(&mut self, key: u64, value: u64) -> Result<(), Trouble> {
        if self.held.len() >= self.room && !self.held.contains_key(&key) {
            return Err(Trouble::Refused(key));
        }
        self.held.insert(key, value);
        Ok(())
    }
    fn find(&self, key: u64) -> Option<u64> {
        self.held.get(&key).copied()
    }
    fn size(&self) -> usize {
        self.held.len()
    }
}

pub struct ~t~Short {
    keys: [u64; ~most~],
    values: [u64; ~most~],
    next: usize,
}

impl ~t~Store for ~t~Short {
    fn put(&mut self, key: u64, value: u64) -> Result<(), Trouble> {
        let at = self.next % ~most~;
        self.keys[at] = key;
        self.values[at] = value;
        self.next += 1;
        Ok(())
    }
    fn find(&self, key: u64) -> Option<u64> {
        for i in 0..std::cmp::min(self.next, ~most~) {
            if self.keys[i] == key {
                return Some(self.values[i]);
            }
        }
        None
    }
    fn size(&self) -> usize {
        std::cmp::min(self.next, ~most~)
    }
}

fn keep_~n~<S: ~t~Store>(store: &mut S, key: u64, value: u64) -> Result<(), Trouble> {
    let before = store.find(key).unwrap_or(0);
    store.put(key, before.wrapping_add(~a~))
}

fn work_~n~<S: ~t~Store>(store: &mut S, seed: u64) -> u64 {
    let mut refused = 0u64;
    for i in 0..~count~u64 {
        match keep_~n~(store, seed.wrapping_add(i * ~k~) % 50, seed ^ i) {
            Ok(()) => {}
            Err(Trouble::Refused(key)) => refused += key + 1,
            Err(_) => refused += 1000,
        }
    }
    let mut total = refused;
    for key in 0..50u64 {
        if let Some(value) = store.find(key) {
            total = total.wrapping_mul(31).wrapping_add(value);
        }
    }
    total.wrapping_add(store.size() as u64)
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let mut memory = ~t~Memory { held: HashMap::new(), room: ~room~ };
    let mut total = work_~n~(&mut memory, seed);
    let mut short = ~t~Short { keys: [0; ~most~], values: [0; ~most~], next: 0 };
    total = total.wrapping_mul(3).wrapping_add(work_~n~(&mut short, seed));
    journal.note(~k~, total % 4096);
    Ok(total)
}
""", **text), fill("""
def run_~n~(seed, journal):
    held, refused = {}, 0
    ring, next = [None] * ~most~, 0
    for i in range(~count~):
        key, value = ((seed + i * ~k~) & M) % 50, seed ^ i
        if len(held) >= ~room~ and key not in held:
            refused += key + 1
        else:
            held[key] = (held.get(key, 0) + ~a~) & M
        before = next_found([one for one in ring if one], key)
        ring[next % ~most~] = (key, (before + ~a~) & M)
        next += 1
    first = refused
    for key in sorted(held):
        first = (first * 31 + held[key]) & M
    second = 0
    kept = [one for one in ring if one]
    for key in range(50):
        if any(one[0] == key for one in kept):
            second = (second * 31 + next_found(kept, key)) & M
    total = ((first + len(held)) * 3 + second + len(kept)) & M
    journal.note(~k~, total % 4096)
    return total
""", **text))
    m.runs.append(f"run_{n}")


def containers(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.journal", "Journal")
    m.use("core.trouble", "Trouble")
    m.use("core.weigh", "Weigh")
    a, b = m.rule(20), m.rule(20)
    text = {"n": n, "t": t, "count": r.randrange(5, 30), "k": r.randrange(3, 90), "q": r.randrange(2, 9), "a": call(a, "x", "7") if a else "(x ^ 7)", "b": call(b, "x.right", "x.left") if b else "(x.right ^ x.left)", "bp": call(b, "x[1]", "x[0]") if b else "(x[1] ^ x[0])"}
    m.add(fill("""
pub struct ~t~Heap<T> {
    items: Vec<T>
    moves: u64
}

impl<T: Weigh> ~t~Heap<T> {
    pub fn new() -> ~t~Heap<T> {
        ~t~Heap { items: [], moves: 0 }
    }
    pub fn len(self) -> usize {
        self.items.len
    }
    pub fn put(mut self, move item: T)
        needs Alloc
    {
        self.items.push(move item)
        var at = self.items.len - 1
        while at > 0 {
            let up = (at - 1) / 2
            if self.items[up].weight() >= self.items[at].weight() { break }
            self.items.swap(up, at)
            self.moves += 1
            at = up
        }
    }
    pub fn take(mut self) -> Option<T> {
        if self.items.len == 0 { return None }
        let first = self.items.swap_remove(0)
        var at = 0usize
        loop {
            var best = at
            for child in at * 2 + 1..min(at * 2 + 3, self.items.len) {
                if self.items[child].weight() > self.items[best].weight() { best = child }
            }
            if best == at { break }
            self.items.swap(best, at)
            self.moves += 1
            at = best
        }
        Some(move first)
    }
}

struct ~t~Pair {
    left: u64
    right: u64
}

impl Weigh for ~t~Pair {
    fn weight(self) -> u64 { self.left *% ~q~ +% self.right }
}

fn fold_~n~<T, A>(xs: [T], move start: A, f: fn(move A, T) -> A) -> A {
    var held = move start
    for x in xs { held = f(move held, x) }
    held
}

fn picked_~n~<T: Copy>(xs: [T], keep: fn(T) -> bool) -> Vec<T>
    needs Alloc
{
    var out: Vec<T> = []
    for x in xs {
        if keep(x) { out.push(x) }
    }
    out
}

fn drained_~n~<T: Weigh>(mut heap: ~t~Heap<T>) -> u64 {
    var total = heap.len() as u64
    while heap.take() is Some(item) { total = total *% ~q~ +% item.weight() }
    total
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    var numbers: ~t~Heap<u64> = ~t~Heap.new()
    var pairs: ~t~Heap<~t~Pair> = ~t~Heap.new()
    var plain: Vec<u64> = []
    var both: Vec<~t~Pair> = []
    for i in 0..~count~u64 {
        let x = (seed +% i *% 7919) % 10007
        plain.push(x)
        numbers.put(x *% 100 +% i)
        both.push(~t~Pair { left: x, right: i })
        pairs.put(~t~Pair { left: x % 13 *% 100 +% i, right: 1 })
    }
    let limit = seed % 10007
    let large = picked_~n~(plain, |x| x > limit)
    if large.len > ~count~ { fail Refused(large.len as u64) }
    let first = fold_~n~(large, 1u64, |sum, x| sum *% 33 +% ~a~)
    let second = fold_~n~(both, 2u64, |sum, x| (sum ^ x.left) +% ~b~)
    Journal.note(~k~, large.len as u64)
    drained_~n~(mut numbers) ^ drained_~n~(mut pairs) ^ first +% second
}
""", **text), fill("""
pub struct ~t~Heap<T> {
    items: Vec<T>,
    moves: u64,
}

impl<T: Weigh> ~t~Heap<T> {
    pub fn new() -> ~t~Heap<T> {
        ~t~Heap { items: Vec::new(), moves: 0 }
    }
    pub fn len(&self) -> usize {
        self.items.len()
    }
    pub fn put(&mut self, item: T) {
        self.items.push(item);
        let mut at = self.items.len() - 1;
        while at > 0 {
            let up = (at - 1) / 2;
            if self.items[up].weight() >= self.items[at].weight() {
                break;
            }
            self.items.swap(up, at);
            self.moves += 1;
            at = up;
        }
    }
    pub fn take(&mut self) -> Option<T> {
        if self.items.is_empty() {
            return None;
        }
        let first = self.items.swap_remove(0);
        let mut at = 0usize;
        loop {
            let mut best = at;
            for child in at * 2 + 1..std::cmp::min(at * 2 + 3, self.items.len()) {
                if self.items[child].weight() > self.items[best].weight() {
                    best = child;
                }
            }
            if best == at {
                break;
            }
            self.items.swap(best, at);
            self.moves += 1;
            at = best;
        }
        Some(first)
    }
}

struct ~t~Pair {
    left: u64,
    right: u64,
}

impl Weigh for ~t~Pair {
    fn weight(&self) -> u64 {
        self.left.wrapping_mul(~q~).wrapping_add(self.right)
    }
}

fn fold_~n~<T, A>(xs: &[T], start: A, f: impl Fn(A, &T) -> A) -> A {
    let mut held = start;
    for x in xs {
        held = f(held, x);
    }
    held
}

fn picked_~n~<T: Copy>(xs: &[T], keep: impl Fn(T) -> bool) -> Vec<T> {
    let mut out: Vec<T> = Vec::new();
    for x in xs {
        if keep(*x) {
            out.push(*x);
        }
    }
    out
}

fn drained_~n~<T: Weigh>(heap: &mut ~t~Heap<T>) -> u64 {
    let mut total = heap.len() as u64;
    while let Some(item) = heap.take() {
        total = total.wrapping_mul(~q~).wrapping_add(item.weight());
    }
    total
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let mut numbers: ~t~Heap<u64> = ~t~Heap::new();
    let mut pairs: ~t~Heap<~t~Pair> = ~t~Heap::new();
    let mut plain: Vec<u64> = Vec::new();
    let mut both: Vec<~t~Pair> = Vec::new();
    for i in 0..~count~u64 {
        let x = seed.wrapping_add(i * 7919) % 10007;
        plain.push(x);
        numbers.put(x * 100 + i);
        both.push(~t~Pair { left: x, right: i });
        pairs.put(~t~Pair { left: x % 13 * 100 + i, right: 1 });
    }
    let limit = seed % 10007;
    let large = picked_~n~(&plain, |x| x > limit);
    if large.len() > ~count~ {
        return Err(Trouble::Refused(large.len() as u64));
    }
    let first = fold_~n~(&large, 1u64, |sum, &x| sum.wrapping_mul(33).wrapping_add(~a~));
    let second = fold_~n~(&both, 2u64, |sum, x| (sum ^ x.left).wrapping_add(~b~));
    journal.note(~k~, large.len() as u64);
    Ok(drained_~n~(&mut numbers) ^ drained_~n~(&mut pairs) ^ first.wrapping_add(second))
}
""", **text), fill("""
def run_~n~(seed, journal):
    plain = [((seed + i * 7919) & M) % 10007 for i in range(~count~)]
    def drained(weights):
        total = len(weights)
        for weight in sorted(weights, reverse=True):
            total = (total * ~q~ + weight) & M
        return total
    large = [x for x in plain if x > seed % 10007]
    first, second = 1, 2
    for x in large:
        first = (first * 33 + ~a~) & M
    for x in [(x, i) for i, x in enumerate(plain)]:
        second = ((second ^ x[0]) + ~bp~) & M
    journal.note(~k~, len(large))
    numbers = drained([x * 100 + i for i, x in enumerate(plain)])
    pairs = drained([(x % 13 * 100 + i) * ~q~ + 1 for i, x in enumerate(plain)])
    return numbers ^ pairs ^ ((first + second) & M)
""", **text))
    m.runs.append(f"run_{n}")


def reports(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.journal", "Journal")
    m.use("core.trouble", "Trouble")
    m.use("core.mixing", "mix_bytes")
    columns = r.sample(FIRST, r.randrange(2, 9))
    rule = [m.rule(20) for _ in columns]
    widths = [r.randrange(6, 14) for _ in columns]
    count = r.randrange(3, 14)
    values = [f"{call(one, 'seed +% i', 'i')} % 10000" if one else f"(seed +% i *% {w}) % 10000" for one, w in zip(rule, widths)]
    pythons = [v.replace("seed +% i *%", "seed + i *").replace("seed +% i", "(seed + i & M)") if one else f"((seed + i * {w}) & M) % 10000" for v, one, w in zip(values, rule, widths)]
    rusts = [v.replace("seed +% i", "seed.wrapping_add(i)") if one else f"seed.wrapping_add(i * {w}) % 10000" for v, one, w in zip(values, rule, widths)]
    text = {"n": n, "t": t, "count": count, "k": r.randrange(3, 90), "columns": len(columns)}
    m.add(fill("""
struct ~t~Row {
    name: String
""" + "\n".join(f"    {c}: u64" for c in columns) + """
}

const TITLES_OF_~N~: [str; ~columns~] = [""" + ", ".join(f'"{c}"' for c in columns) + """]

fn line_of_~n~(row: ~t~Row, mut out: String)
    needs Alloc
{
    out.push_str("{row.name:<12}|""" + "|".join(f"{{row.{c}:>{w}}}" for c, w in zip(columns, widths)) + """\\n")
}

fn rows_of_~n~(seed: u64) -> Vec<~t~Row>
    needs Alloc
{
    (0..~count~u64).map(|i| ~t~Row {
        name: "row {i}",
""" + ",\n".join(f"        {c}: {v}" for c, v in zip(columns, values)) + """
    }).collect()
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    let rows = rows_of_~n~(seed)
    var out = String.new()
    for title in TITLES_OF_~N~ {
        if !out.is_empty() { out.push_str(", ") }
        out.push_str(title)
    }
    out.push('\\n')
    for row in rows { line_of_~n~(row, mut out) }
    let sums = [""" + ", ".join(f"rows.iter().map(|row| row.{c}).sum()" for c in columns) + """]
    let most = sums.iter().max() else { fail Broken(NoColumns) }
    out.push_str("most {most}")
    Journal.note(~k~, out.len as u64)
    mix_bytes(out.bytes())
}
""", **text | {"N": n.upper()}), fill("""
struct ~t~Row {
    name: String,
""" + "\n".join(f"    {c}: u64," for c in columns) + """
}

const TITLES_OF_~N~: [&str; ~columns~] = [""" + ", ".join(f'"{c}"' for c in columns) + """];

fn line_of_~n~(row: &~t~Row, out: &mut String) {
    out.push_str(&format!(
        "{:<12}|""" + "|".join(f"{{:>{w}}}" for w in widths) + """\\n",
        row.name, """ + ", ".join(f"row.{c}" for c in columns) + """
    ));
}

fn rows_of_~n~(seed: u64) -> Vec<~t~Row> {
    (0..~count~u64)
        .map(|i| ~t~Row {
            name: format!("row {i}"),
""" + "\n".join(f"            {c}: {v}," for c, v in zip(columns, rusts)) + """
        })
        .collect()
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let rows = rows_of_~n~(seed);
    let mut out = String::new();
    for title in TITLES_OF_~N~ {
        if !out.is_empty() {
            out.push_str(", ");
        }
        out.push_str(title);
    }
    out.push('\\n');
    for row in &rows {
        line_of_~n~(row, &mut out);
    }
    let sums = [""" + ", ".join(f"rows.iter().map(|row| row.{c}).sum::<u64>()" for c in columns) + """];
    let Some(most) = sums.iter().max() else {
        return Err(Trouble::Broken(Flaw::NoColumns));
    };
    out.push_str(&format!("most {most}"));
    journal.note(~k~, out.len() as u64);
    Ok(mix_bytes(out.as_bytes()))
}
""", **text | {"N": n.upper()}), fill("""
def run_~n~(seed, journal):
    rows = [[""" + ", ".join(pythons) + """] for i in range(~count~)]
    out = """ + repr(", ".join(columns) + "\n") + """
    for i, row in enumerate(rows):
        out += f"{f'row {i}':<12}|" + "|".join(f"{value:>{width}}" for value, width in zip(row, """ + repr(widths) + """)) + "\\n"
    out += f"most {max(sum(column) for column in zip(*rows))}"
    journal.note(~k~, len(out))
    return mix_bytes(out.encode())
""", **text))
    m.runs.append(f"run_{n}")


def writers(m):
    r = m.r
    n, t = m.names.fresh()
    m.use("core.journal", "Journal")
    m.use("core.trouble", "Trouble")
    m.use("core.mixing", "mix_bytes")
    limits = [(f"{w.upper()}_OF_{n.upper()}", r.randrange(2, 5000)) for w in r.sample("LIMIT STEP MASK START SCALE SHARE OFFSET BASE".split(), r.randrange(2, 8))]
    text = {"n": n, "t": t, "deep": r.randrange(6, 20), "k": r.randrange(3, 90)}
    parts, made = [[], [], []], []
    for _ in range(r.randrange(8, 45)):
        name = f"{r.choice('put add show write place mark sum check'.split())}_{m.names.fresh()[0]}"
        with_text = r.random() < 0.4
        body, cost, noted = [[], [], []], 1, False
        def say(dream, rust, python, by=0):
            for out, text in zip(body, (dream, rust, python)):
                if text is not None:
                    out.append("        " + "    " * by + text)
        def step(by):
            nonlocal cost, noted
            kind = r.randrange(12)
            label = r.choice(FIRST)
            limit, number = r.choice(limits)
            rule = m.rule(12)
            d, u, p = [(f"value % {number}", f"value % {number}", f"value % {number}"), (f"value / {limit}", f"value / {limit}", f"value // {number}"), (f"self.count + {limit}", f"self.count + {limit}", f"self.count + {number}")][r.randrange(3)]
            if rule and r.random() < 0.6:
                d, u, p = (call(rule, one, other) for one, other in ((d, limit), (u, limit), (p, str(number))))
            if kind < 4:
                say(f'self.field("{label}", {d})?', f'self.field("{label}", {u})?;', f'self.field("{label}", {p})', by)
            elif kind < 6:
                shown = f"{label} {{value}} of {{self.count}}, {{self.depth}} deep"
                say(f'self.text("{shown}")', f'self.text(&format!("{label} {{value}} of {{}}, {{}} deep", self.count, self.depth));', f'self.text(f"{shown}")', by)
            elif kind == 6 and by == 0:
                say(f'self.open("{label}")?', f'self.open("{label}")?;', f'self.open("{label}")', by)
                step(by)
                step(by)
                say("self.close()?", "self.close()?;", "self.close()", by)
            elif kind < 10 and made:
                other, words, price = r.choice(made)
                if cost + price > 60:
                    return say("self.count += 1", "self.count += 1;", "self.count += 1", by)
                cost += price
                more = [f', "{label}"', f', "{label}"', f', "{label}"'] if words else ["", "", ""]
                say(f"self.{other}(value / {number % 7 + 2}{more[0]})?", f"self.{other}(value / {number % 7 + 2}{more[1]}, journal)?;", f"self.{other}(value // {number % 7 + 2}{more[2]}, journal)", by)
            elif kind == 10:
                noted = True
                say(f"Journal.note({number}, {d})", f"journal.note({number}, {u});", f"journal.note({number}, {p})", by)
            else:
                say("self.count += 1", "self.count += 1;", "self.count += 1", by)
        for _ in range(r.randrange(1, 7)):
            if r.random() < 0.3:
                k = r.randrange(2, 9)
                say(f"if value % {k} == {k // 2} {{", f"if value % {k} == {k // 2} {{", f"if value % {k} == {k // 2}:")
                step(1)
                if r.random() < 0.4:
                    say("} else {", "} else {", "else:")
                    step(1)
                say("}", "}", None)
            else:
                step(0)
        if not any("self." in line for line in body[0]):
            say("self.count += value % 3", "self.count += value % 3;", "self.count += value % 3")
        if with_text:
            say("self.text(label)", "self.text(label);", "self.text(label)")
        label = [", label: str", ", label: &str", ", label"] if with_text else ["", "", ""]
        parts[0].append(f"    fn {name}(mut self, value: u64{label[0]})\n        needs Alloc, Journal\n        fails Trouble\n    {{\n" + "\n".join(body[0]) + "\n    }")
        parts[1].append(f"    fn {name}(&mut self, value: u64{label[1]}, journal: &mut dyn Journal) -> Result<(), Trouble> {{\n" + "\n".join(body[1]) + "\n        Ok(())\n    }")
        parts[2].append(f"    def {name}(self, value{label[2]}, journal):\n" + "\n".join(body[2]))
        made.append((name, with_text, cost + 1))
    calls = r.sample(made, min(len(made), 6))
    word = lambda i, words: f', "{FIRST[i * 7]}"' if words else ""
    m.add(fill("\n".join(f"const {name}: u64 = {value}" for name, value in limits) + """

struct ~t~Writer {
    out: String
    depth: usize = 0
    count: u64 = 0
}

impl ~t~Writer {
    fn text(mut self, text: str)
        needs Alloc
    {
        for _ in 0..self.depth { self.out.push(' ') }
        self.out.push_str(text)
        self.out.push('\\n')
    }
    fn open(mut self, name: str)
        needs Alloc
        fails Trouble
    {
        if self.depth >= ~deep~ { fail TooDeep { size: self.depth } }
        self.text("{name} [")
        self.depth += 1
    }
    fn close(mut self)
        needs Alloc
        fails Trouble
    {
        if self.depth == 0 { fail Missing { what: self.count } }
        self.depth -= 1
        self.text("]")
    }
    fn field(mut self, name: str, value: u64)
        needs Alloc
        fails Trouble
    {
        if name.is_empty() { fail Refused(value) }
        self.count += 1
        self.text("{name}: {value % 1000}")
    }
""" + "\n".join(parts[0]) + """
}

pub fn run_~n~(seed: u64) -> u64
    needs Alloc, Journal
    fails Trouble
{
    var writer = ~t~Writer { out: String.new() }
""" + "\n".join(f"    writer.{name}(seed >> {i}{word(i, words)})?" for i, (name, words, _) in enumerate(calls)) + """
    mix_bytes(writer.out.bytes()) +% writer.count
}
""", **text), fill("\n".join(f"const {name}: u64 = {value};" for name, value in limits) + """

struct ~t~Writer {
    out: String,
    depth: usize,
    count: u64,
}

impl ~t~Writer {
    fn text(&mut self, text: &str) {
        for _ in 0..self.depth {
            self.out.push(' ');
        }
        self.out.push_str(text);
        self.out.push('\\n');
    }
    fn open(&mut self, name: &str) -> Result<(), Trouble> {
        if self.depth >= ~deep~ {
            return Err(Trouble::TooDeep { size: self.depth });
        }
        self.text(&format!("{name} ["));
        self.depth += 1;
        Ok(())
    }
    fn close(&mut self) -> Result<(), Trouble> {
        if self.depth == 0 {
            return Err(Trouble::Missing { what: self.count });
        }
        self.depth -= 1;
        self.text("]");
        Ok(())
    }
    fn field(&mut self, name: &str, value: u64) -> Result<(), Trouble> {
        if name.is_empty() {
            return Err(Trouble::Refused(value));
        }
        self.count += 1;
        self.text(&format!("{name}: {}", value % 1000));
        Ok(())
    }
""" + "\n".join(parts[1]) + """
}

pub fn run_~n~(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {
    let mut writer = ~t~Writer { out: String::new(), depth: 0, count: 0 };
""" + "\n".join(f"    writer.{name}(seed >> {i}{word(i, words)}, journal)?;" for i, (name, words, _) in enumerate(calls)) + """
    Ok(mix_bytes(writer.out.as_bytes()).wrapping_add(writer.count))
}
""", **text), fill("""
class ~t~Writer:
    def __init__(self):
        self.out, self.depth, self.count = [], 0, 0
    def text(self, text):
        self.out.append(" " * self.depth + text + "\\n")
    def open(self, name):
        self.text(f"{name} [")
        self.depth += 1
    def close(self):
        self.depth -= 1
        self.text("]")
    def field(self, name, value):
        self.count += 1
        self.text(f"{name}: {value % 1000}")
""" + "\n".join(parts[2]) + """

def run_~n~(seed, journal):
    writer = ~t~Writer()
""" + "\n".join(f"    writer.{name}(seed >> {i}{word(i, words)}, journal)" for i, (name, words, _) in enumerate(calls)) + """
    return (mix_bytes("".join(writer.out).encode()) + writer.count) & M
""", **text))
    m.runs.append(f"run_{n}")


CORE = {
    "weigh": ("""
pub trait Weigh {
    fn weight(self) -> u64
    fn outweighs(self, limit: u64) -> bool { self.weight() > limit }
}

impl Weigh for u64 {
    fn weight(self) -> u64 { self }
}

pub fn total_weight<T: Weigh>(xs: [T]) -> u64 {
    var total = 0u64
    for x in xs { total = total *% 31 +% x.weight() }
    total
}

pub fn heaviest<T: Weigh>(xs: [T]) -> Option<usize> {
    var best: Option<usize> = None
    var most = 0u64
    for i in 0..xs.len {
        if best is None || xs[i].outweighs(most) {
            best = Some(i)
            most = xs[i].weight()
        }
    }
    best
}
""", """
pub trait Weigh {
    fn weight(&self) -> u64;
    fn outweighs(&self, limit: u64) -> bool {
        self.weight() > limit
    }
}

impl Weigh for u64 {
    fn weight(&self) -> u64 {
        *self
    }
}

pub fn total_weight<T: Weigh>(xs: &[T]) -> u64 {
    let mut total = 0u64;
    for x in xs {
        total = total.wrapping_mul(31).wrapping_add(x.weight());
    }
    total
}

pub fn heaviest<T: Weigh>(xs: &[T]) -> Option<usize> {
    let mut best: Option<usize> = None;
    let mut most = 0u64;
    for i in 0..xs.len() {
        if best.is_none() || xs[i].outweighs(most) {
            best = Some(i);
            most = xs[i].weight();
        }
    }
    best
}
"""),
    "journal": ("""
pub service Journal {
    fn note(code: u32, value: u64)
}

pub struct Tally {
    count: u64 = 0
    sum: u64 = 0
}

pub struct Counting {
    into: mut Tally
}

impl Journal for Counting {
    fn note(mut self, code: u32, value: u64) {
        self.into.count += 1
        self.into.sum = (self.into.sum *% 33 +% value) ^ code as u64
    }
}

pub struct Silent

impl Journal for Silent {
    fn note(self, code: u32, value: u64) {}
}
""", """
pub trait Journal {
    fn note(&mut self, code: u32, value: u64);
}

~mark~[derive(Default)]
pub struct Counting {
    pub count: u64,
    pub sum: u64,
}

impl Journal for Counting {
    fn note(&mut self, code: u32, value: u64) {
        self.count += 1;
        self.sum = self.sum.wrapping_mul(33).wrapping_add(value) ^ code as u64;
    }
}

pub struct Silent;

impl Journal for Silent {
    fn note(&mut self, _code: u32, _value: u64) {}
}
"""),
    "trouble": ("""
pub enum Trouble {
    Missing { what: u64 }
    Refused(u64)
    TooDeep { size: usize }
    Broken(Flaw)
}

@derive(Eq, Debug)
pub enum Flaw {
    Letter
    NotANumber
    NoStart
    Settings
    Taken
    NoColumns
}

impl Flaw {
    pub fn text(self) -> str {
        match self {
            Letter => "a letter nobody knows"
            NotANumber => "no number"
            NoStart => "nothing starts here"
            Settings => "the settings are wrong"
            Taken => "wrong settings were taken"
            NoColumns => "no columns"
        }
    }
}

impl Display for Trouble {
    fn fmt(self, mut out: Fmt) {
        match self {
            Missing { what } => out.write("{what} is missing")
            Refused(value) => out.write("{value} was refused")
            TooDeep { size } => out.write("too deep: {size}")
            Broken(why) => out.write("broken: {why.text()}")
        }
    }
}
""", """
~mark~[derive(Debug)]
pub enum Trouble {
    Missing { what: u64 },
    Refused(u64),
    TooDeep { size: usize },
    Broken(Flaw),
}

~mark~[derive(PartialEq, Debug, Clone, Copy)]
pub enum Flaw {
    Letter,
    NotANumber,
    NoStart,
    Settings,
    Taken,
    NoColumns,
}

impl Flaw {
    pub fn text(self) -> &'static str {
        match self {
            Flaw::Letter => "a letter nobody knows",
            Flaw::NotANumber => "no number",
            Flaw::NoStart => "nothing starts here",
            Flaw::Settings => "the settings are wrong",
            Flaw::Taken => "wrong settings were taken",
            Flaw::NoColumns => "no columns",
        }
    }
}

impl std::fmt::Display for Trouble {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Trouble::Missing { what } => write!(out, "{what} is missing"),
            Trouble::Refused(value) => write!(out, "{value} was refused"),
            Trouble::TooDeep { size } => write!(out, "too deep: {size}"),
            Trouble::Broken(why) => write!(out, "broken: {}", why.text()),
        }
    }
}
"""),
    "table": ("""
pub struct Id<T> {
    index: u32
}

pub struct Table<T> {
    items: Vec<T>
}

impl<T> Table<T> {
    pub fn new() -> Table<T> {
        Table { items: [] }
    }
    pub fn add(mut self, move item: T) -> Id<T>
        needs Alloc
    {
        let index = self.items.len as u32
        self.items.push(move item)
        Id { index }
    }
    pub fn at(self, id: Id<T>) -> view T {
        self.items[id.index as usize]
    }
}
""", """
pub struct Id<T> {
    index: u32,
    of: std::marker::PhantomData<T>,
}

impl<T> Clone for Id<T> {
    fn clone(&self) -> Id<T> {
        *self
    }
}

impl<T> Copy for Id<T> {}

pub struct Table<T> {
    items: Vec<T>,
}

impl<T> Table<T> {
    pub fn new() -> Table<T> {
        Table { items: Vec::new() }
    }
    pub fn add(&mut self, item: T) -> Id<T> {
        let index = self.items.len() as u32;
        self.items.push(item);
        Id { index, of: std::marker::PhantomData }
    }
    pub fn at(&self, id: Id<T>) -> &T {
        &self.items[id.index as usize]
    }
}
"""),
    "mixing": ("""
pub fn mix_bytes(bytes: [u8]) -> u64 {
    var total = 17u64
    for b in bytes { total = (total ^ b as u64) *% 1099511628211 }
    total
}
""", """
pub fn mix_bytes(bytes: &[u8]) -> u64 {
    let mut total = 17u64;
    for b in bytes {
        total = (total ^ *b as u64).wrapping_mul(1099511628211);
    }
    total
}
"""),
}

MODEL = """
import re
M = (1 << 64) - 1

class Counting:
    def __init__(self):
        self.count = self.sum = 0
    def note(self, code, value):
        self.count += 1
        self.sum = ((self.sum * 33 + value) & M) ^ code

def total_weight(xs):
    total = 0
    for x in xs:
        total = (total * 31 + x.weight()) & M
    return total

def heaviest(xs):
    weights = [x.weight() for x in xs]
    return weights.index(max(weights))

def mix_bytes(data):
    total = 17
    for b in data:
        total = (total ^ b) * 1099511628211 & M
    return total

def next_found(kept, key):
    for held, value in kept:
        if held == key:
            return value
    return 0
"""

SECTIONS = [(records, 4), (words, 2), (machine, 2), (formulas, 1), (codec, 2), (graphs, 1), (settings, 2), (services, 2), (containers, 1), (reports, 2), (writers, 7)]


def package(lines, seed):
    r = random.Random(seed)
    names = Names(r)
    known = []
    modules = []
    written = 0
    domains = max(2, min(len(DOMAINS), lines // 4000))
    kinds, shares = zip(*SECTIONS)
    while written < lines:
        domain = DOMAINS[len(modules) % domains]
        if len(modules) >= domains * 24:
            domain = f"{domain}_{len(modules) // (domains * 24)}"
        m = Module(domain, names.fresh()[0], r, names, known)
        size = min(int(r.lognormvariate(5.7, 0.7)), 2500)
        while m.lines() < size:
            rules(m, r.randrange(1, 6))
            r.choices(kinds, shares)[0](m)
        modules.append(m)
        written += m.lines()
    return modules


def results(modules):
    scope = {}
    exec(compile(MODEL + "\n\n".join("\n\n".join(m.python) for m in modules), "model", "exec"), scope)
    journal = scope["Counting"]()
    total, lines, alone = 1, [], {}
    for domain in dict.fromkeys(m.domain for m in modules):
        value = total
        for m in modules:
            if m.domain == domain:
                for run in m.runs:
                    value = (value * 31 + scope[run](value, journal)) & M
                    alone[run] = scope[run](17, scope["Counting"]())
        total = value
        lines.append(f"{domain} {value}")
    lines.append(f"total {total} after {journal.count} notes {journal.sum}")
    return "\n".join(lines) + "\n", alone


def write(modules, out):
    expected, alone = results(modules)
    texts = {}
    for name, (dream, rust) in CORE.items():
        texts[f"dream/core/{name}.dream"] = dream.lstrip("\n")
        texts[f"rust/core/{name}.rs"] = rust.lstrip("\n")
    folders = {"core": sorted(CORE)}
    for m in modules:
        folders.setdefault(m.domain, []).append(m.name)
        uses = dict(m.uses)
        uses["core.journal"] = uses.get("core.journal", set()) | {"Journal"}
        uses["core.trouble"] = uses.get("core.trouble", set()) | {"Trouble"}
        rust_uses = uses | {"core.trouble": uses["core.trouble"] | {"Flaw"}}
        tests = "\n\n".join(f'test "{run[4:].replace("_", " ")} gives what it gave" {{\n    provide Journal = Silent\n    expect {run}(17)? == {alone[run]}\n}}' for run in m.runs)
        head = lambda uses: "\n".join(f"use {path}.{next(iter(items)) if len(items) == 1 else '{' + ', '.join(sorted(items)) + '}'}" for path, items in sorted(uses.items()))
        uses["core.journal"] = uses["core.journal"] | {"Silent"}
        texts[f"dream/{m.path.replace('.', '/')}.dream"] = head(uses) + "\n\n" + "\n\n".join(m.dream) + "\n\n" + tests + "\n"
        rust = "\n".join(f"use crate::{path.replace('.', '::')}::{{{', '.join(sorted(items - {'Silent'}))}}};" for path, items in sorted(rust_uses.items()) if not path.startswith("std"))
        body = "\n\n".join(m.rust)
        std = [name for name in ("HashMap", "VecDeque") if name in body]
        if std:
            rust += f"\nuse std::collections::{{{', '.join(std)}}};"
        checks = "\n".join(f"    #[test]\n    fn {run[4:]}_gives_what_it_gave() {{\n        assert_eq!({run}(17, &mut Silent).unwrap(), {alone[run]});\n    }}" for run in m.runs)
        texts[f"rust/{m.path.replace('.', '/')}.rs"] = f"{rust}\n\n{body}\n\n#[cfg(test)]\nmod tests {{\n    use super::*;\n    use crate::core::journal::Silent;\n{checks}\n}}\n"
    domains = [d for d in folders if d != "core"]
    for d in domains:
        inside = [m for m in modules if m.domain == d and m.runs]
        uses = "\n".join(f"use {m.path}.{m.runs[0] if len(m.runs) == 1 else '{' + ', '.join(sorted(m.runs)) + '}'}" for m in inside)
        texts[f"dream/{d}/all.dream"] = f"use core.journal.Journal\nuse core.trouble.Trouble\n{uses}\n\npub fn run_all_{d}(seed: u64) -> u64\n    needs Alloc, Journal\n    fails Trouble\n{{\n    var total = seed\n" + "".join(f"    total = total *% 31 +% {run}(total)?\n" for m in inside for run in m.runs) + "    total\n}\n"
        uses = "\n".join(f"use crate::{d}::{m.name}::{{{', '.join(sorted(m.runs))}}};" for m in inside)
        texts[f"rust/{d}/all.rs"] = f"use crate::core::journal::Journal;\nuse crate::core::trouble::Trouble;\n{uses}\n\npub fn run_all_{d}(seed: u64, journal: &mut dyn Journal) -> Result<u64, Trouble> {{\n    let mut total = seed;\n" + "".join(f"    total = total.wrapping_mul(31).wrapping_add({run}(total, journal)?);\n" for m in inside for run in m.runs) + "    Ok(total)\n}\n"
        folders[d].append("all")
    for folder, inside in folders.items():
        texts[f"rust/{folder}/mod.rs"] = "\n".join(f"pub mod {name};" for name in inside) + "\n"
    texts["dream/main.dream"] = "use core.journal.{Counting, Journal, Tally}\nuse core.trouble.Trouble\n" + "\n".join(f"use {d}.all.run_all_{d}" for d in domains) + "\n\nfn work() -> u64\n    needs Alloc, Journal, Out\n    fails Trouble\n{\n    var total = 1u64\n" + "".join(f'    total = run_all_{d}(total)?\n    Out.println("{d} {{total}}")\n' for d in domains) + '    total\n}\n\nfn main()\n    needs Alloc, Out\n    fails Trouble\n{\n    var tally = Tally {}\n    var total = 0u64\n    {\n        provide Journal = Counting { into: mut tally }\n        total = work()?\n    }\n    Out.println("total {total} after {tally.count} notes {tally.sum}")\n}\n'
    texts["rust/main.rs"] = "#![allow(unused, warnings)]\n" + "\n".join(f"mod {d};" for d in folders) + "\nuse crate::core::journal::Counting;\nuse crate::core::trouble::Trouble;\n\nfn main() -> Result<(), Trouble> {\n    let mut journal = Counting::default();\n    let mut total = 1u64;\n" + "".join(f'    total = {d}::all::run_all_{d}(total, &mut journal)?;\n    println!("{d} {{total}}");\n' for d in domains) + '    println!("total {total} after {} notes {}", journal.count, journal.sum);\n    Ok(())\n}\n'
    texts["dream/main.expect"] = expected
    for path, text in texts.items():
        place = out / path
        place.parent.mkdir(parents=True, exist_ok=True)
        place.write_text(text.replace("~mark~", "#"), newline="\n")
    return sum(text.count("\n") for path, text in texts.items() if path.endswith(".dream"))


def main():
    lines, out, seed = int(sys.argv[1]), Path(sys.argv[2]), int(sys.argv[3]) if len(sys.argv) > 3 else 1
    print(write(package(lines, seed), out), "lines of Dream")


if __name__ == "__main__":
    main()
