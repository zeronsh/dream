import collections
import concurrent.futures as cf
import os
import pathlib
import random
import re
import subprocess
import sys
import tempfile
import threading
import time

import since

ROOT = since.ROOT
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or ROOT / "target/given_back")
MODES = ["--debug", "-O"]
WITHOUT = os.environ.get("WITHOUT")
CHAINS = float(os.environ.get("CHAINS") or 0)
FREES = rb"        if class >= SIZE_CLASSES \{ return self\.free_large\(p\) \}\n        self\.give_block\(class, p\)\n"
GROWS = rb"        if class != 0 \{ self\.give_block\(class, p\) \}\n"
CHUNKS = rb"(?<=\nfn NAME\(chunk: usize, bytes: usize)[^{]*\n\{\n(.*?\n)\}\n"
FILLED = 165
HEAD = """use std.lock.Lock
use std.refs.Ref
use std.thread.{Threads, threads}
@derive(Clone)
struct Item { name: String, all: Vec<String>, n: usize }
struct Look { text: str, n: usize }
enum Bad { Short, Named(String) }
enum Shape { Empty, Text(String), Two(String, Vec<String>) }
trait Named { fn name(self) -> str; fn made_name(self) -> String needs Alloc; fn take(move self) -> String }
impl Named for Item { fn name(self) -> str { self.name } fn made_name(self) -> String needs Alloc { "{self.name}!".to_string() } fn take(move self) -> String { self.name } }
{a}fn made(s: str) -> String needs Alloc { "{s}~".to_string() }
{b}fn list(s: str) -> Vec<String> needs Alloc { ["{s}0", "{s}1-x", "{s}2"] }
{c}fn item(s: str) -> Item needs Alloc { Item { name: made(s), all: list(s), n: s.len } }
fn items(s: str) -> Vec<Item> needs Alloc { [item(s), item("i"), item(s)] }
fn lists(s: str) -> Vec<Vec<String>> needs Alloc { [list(s), list("l")] }
{d}fn pair(s: str) -> (String, usize) needs Alloc { (made(s), 7) }
{e}fn maybe(s: str) -> String? needs Alloc { if s.len % 5 == 4 { None } else { Some(made(s)) } }
fn gives(s: str) -> Iter<String> needs Alloc { for i in 0..3usize { yield "{s}{i}" } }
{i}fn boxed(s: str) -> Box<String> needs Alloc { Box.new(made(s)) }
fn boxed_item(s: str) -> Box<Item> needs Alloc { Box.new(item(s)) }
{j}fn tried(s: str) -> String needs Alloc fails Bad { if s.len % 3 == 0 { fail Bad.Named(made(s)) }; made(s) }
fn tried_list(s: str) -> Vec<String> needs Alloc fails Bad { let a = tried(s)?; [move a, tried("no")?] }
fn shape(s: str) -> Shape needs Alloc { match s.len { 1 => Shape.Empty, 2 => Shape.Text(made(s)), _ => Shape.Two(made(s), list(s)) } }
fn hidden(s: str) -> any Named needs Alloc { item(s) }
fn each(move all: Vec<String>) -> Iter<String> { for x in all.into_iter() { yield move x } }
struct Keeps<F> { f: F }
fn picks(move all: Vec<String>, keep: fn(String) -> bool) -> String? { for x in all.into_iter() { if keep(x) { return Some(move x) } }; None }
fn views(all: Vec<String>) -> Iter<str> from all { for x in all { yield x } }
fn deeper(s: str, n: usize) -> Iter<String> needs Alloc { if n > 0 { for x in deeper(s, n - 1) { yield made(x) } } else { yield made(s) } }
fn map_of(s: str) -> Map<String, String> needs Alloc {
    var m: Map<String, String> = Map.new()
    m.insert("k".to_string(), made(s))
    m
}
{f}fn pick(a: str, b: str) -> str from (a, b) { if a.len > b.len { a } else { b } }
{g}fn same<T>(move x: T) -> T { x }
{h}fn calls<T>(f: fn() -> T) -> T { f() }
fn noise(n: usize) -> usize needs Alloc {
    var k = 0
    for i in 0..n { k += list("noise{i}").len + made("a longer noise {i}").len }
    k
}
"""


def compiler_that_fills(compiler, folder):
    folder.mkdir()
    text = pathlib.Path(compiler).read_bytes()

    def put(found, new):
        nonlocal text
        places = list(re.finditer(found, text, re.S))
        if len(places) != 1 or len(new) > places[0].end(places[0].lastindex or 0) - places[0].start(places[0].lastindex or 0):
            sys.exit(f"the std in {compiler} is not of the kind this program changes: {len(places)} places of {found[:60]}")
        start, end = places[0].span(places[0].lastindex or 0)
        text = text[:start] + new[:-1] + b" " * (end - start - len(new)) + b"\n" + text[end:]

    put(FREES, f"if size > 3&&p.load()=={FILLED}&&p.add(size-1).load()=={FILLED}{{panic(\"twice\")}}\nptr_set(p,{FILLED},size)\n".encode())
    put(GROWS, f"        ptr_set(p, {FILLED}, old)\n".encode())
    for name in [b"keep_chunk", b"give_chunk", b"share_chunk"]:
        put(CHUNKS.replace(b"NAME", name), b"    sys.guard(chunk, bytes)\n")
    filling = folder / pathlib.Path(compiler).name
    filling.write_bytes(text)
    filling.chmod(0o755)
    return str(filling)


class Forms:
    def __init__(self, r, at=None):
        self.r, self.n, self.known, self.at, self.one, self.of = r, 0, [("n", "V")], at, at, 0

    def name(self):
        self.n += 1
        return f"t{self.n}"

    def text(self, d):
        return self.make("V", d - 1) if d > 0 else self.r.choice(["n", '"lit"', 'n'])

    def with_name(self, kind, made, d, of):
        r = self.r
        t = self.name()
        self.known.append((t, kind))
        rest = of(t)
        self.known.pop()
        return f"{{ {r.choice(['let', 'let', 'var'])} {t} = {made}; {rest} }}"

    def make(self, kind, d):
        r = self.r
        here = [k for k, of in self.known if of == kind]
        if here and self.one is None and r.random() < 0.25:
            return r.choice(here)
        if d <= 0:
            return {"S": "made(n)", "V": r.choice(["n", '"lit"', "made(n)"]), "L": "list(n)", "I": "item(n)", "P": "pair(n)", "O": "maybe(n)", "A": "items(n)"}[kind]
        S, V, L, I, P, O, A = (lambda k: lambda: self.make(k, d - 1))("S"), (lambda: self.make("V", d - 1)), (lambda: self.make("L", d - 1)), (lambda: self.make("I", d - 1)), (lambda: self.make("P", d - 1)), (lambda: self.make("O", d - 1)), (lambda: self.make("A", d - 1))
        test = lambda: r.choice(["n.len > 2", "n.len % 2 == 0", "n.len == 2"])
        some = lambda: self.make(kind, d - 1)
        x = self.name()
        both = [
            lambda: f"if {test()} {{ {some()} }} else {{ {some()} }}",
            lambda: f"{{ {some()} }}",
            lambda: f"same({r.choice(['', 'move '])}{some()})",
            lambda: f"calls(|| {some()})",
            lambda: f"calls(|| {{ if {test()} {{ return {some()} }}; {some()} }})",
            lambda: f"[{some()}, {some()}][{r.randrange(2)}]",
            lambda: f"({some()}, 1).0",
            lambda: f"Some({some()}) else {{ {some()} }}",
            lambda: self.with_name(kind, some(), d, lambda t: r.choice([t, f"move {t}"])),
            lambda: self.with_name(r.choice("SLIPOA"), self.make(r.choice("SLIPOA"), d - 1), d, lambda t: self.make(kind, d - 1)),
            lambda: f"match n.len {{ 2 => {some()}, _ => {some()} }}",
        ]
        own = {
            "S": [
                lambda: f"made({self.text(d)})", lambda: f"{L()}[{r.randrange(3)}]", lambda: f"{L()}[{r.randrange(3)}]", lambda: f"{I()}.name", lambda: f"{P()}.0",
                lambda: f"{O()} else {{ {S()} }}", lambda: f"{V()}.to_string()", lambda: f"{S()}.clone()", lambda: f"{A()}[{r.randrange(3)}].name", lambda: f"move {L()}[1]",
                lambda: f"match {P()} {{ ({x}, _) => {x} }}", lambda: f"match {O()} {{ Some({x}) => {x}, None => {S()} }}", lambda: f"if {O()} is Some({x}) {{ {x} }} else {{ {S()} }}",
                lambda: f"match {I()} {{ Item {{ name, .. }} => name }}", lambda: self.with_name("L", L(), d, lambda t: f"{t}[1]"), lambda: self.with_name("I", I(), d, lambda t: f"{t}.name"),
                lambda: f"{I()}.all[1]", lambda: f"lists({self.text(d)})[0][1]", lambda: f"gives({self.text(d)}).next() else {{ {S()} }}", lambda: f"{L()}.pop() else {{ {S()} }}",
                lambda: f"{{ let ({x}, _) = {P()}; {x} }}", lambda: f"{{ for {x} in {L()}.into_iter() {{ return move {x} }}; {S()} }}", lambda: f"map_of({self.text(d)}).get(\"k\") else {{ {S()} }}",
            ],
            "V": [
                lambda: S(), lambda: S(), lambda: f"{S()}.as_str()", lambda: f"{V()}.trim()", lambda: f"{V()}[1..]", lambda: f"{V()}.split('-').next() else {{ {V()} }}",
                lambda: f"{L()}[1].as_str()", lambda: f"{I()}.name.as_str()", lambda: f"pick({V()}, {V()})", lambda: f"{L()}.iter().last() else {{ {V()} }}",
                lambda: f"{L()}.iter().max() else {{ {V()} }}", lambda: f"Look {{ text: {V()}, n: 1 }}.text", lambda: f"\"{{{V()}}}\"", lambda: f"{L()}.first() else {{ {V()} }}",
                lambda: self.with_name("S", S(), d, lambda t: r.choice([f"{t}.as_str()", f"{t}[1..]", f"{t}.trim()"])), lambda: f"map_of({self.text(d)}).get(\"k\") else {{ {V()} }}",
                lambda: f"{{ for {x} in {L()}.iter() {{ return {x} }}; {V()} }}", lambda: f"if {O()} is Some({x}) {{ {x}.as_str() }} else {{ {V()} }}",
            ],
            "L": [
                lambda: f"list({self.text(d)})", lambda: f"[{S()}, {S()}, {S()}]", lambda: f"{I()}.all", lambda: f"lists({self.text(d)})[{r.randrange(2)}]", lambda: f"{L()}.clone()",
                lambda: f"{A()}[1].all", lambda: f"match {I()} {{ Item {{ all, .. }} => all }}", lambda: self.with_name("I", I(), d, lambda t: f"{t}.all"),
            ],
            "I": [
                lambda: f"item({self.text(d)})", lambda: f"Item {{ name: {S()}, all: {L()}, n: 1 }}", lambda: f"{A()}[{r.randrange(3)}]", lambda: f"{I()}.clone()", lambda: f"{A()}.pop() else {{ {I()} }}",
                lambda: self.with_name("A", A(), d, lambda t: f"{t}[1]"),
            ],
            "P": [lambda: f"({S()}, 3)", lambda: f"pair({self.text(d)})", lambda: f"({I()}.name, 2)", lambda: f"(move {L()}[1], 2)"],
            "O": [lambda: f"Some({S()})", lambda: f"maybe({self.text(d)})", lambda: f"{L()}.pop()", lambda: f"gives({self.text(d)}).next()", lambda: f"Some(move {L()}[2])", lambda: f"Some({I()}.name)"],
            "A": [lambda: f"items({self.text(d)})", lambda: f"[{I()}, {I()}, {I()}]"],
        }[kind]
        y = self.name()
        b = self.make(r.choice("SLIPOA"), d - 1)
        inner = lambda: r.choice(["provide Alloc = Heap {}; ", "provide Alloc = Arena {}; "])
        both += [
            lambda: f"{{ {inner()}{some()} }}",
            lambda: f"{{ {inner()}same({some()}) }}",
            lambda: f"{{ let {x} = {some()}; {inner()}noise(1); {x} }}",
            lambda: f"{{ var {x} = {some()}; {{ {inner()}noise(1); {x} = {some()} }}; {x} }}",
            lambda: f"{{ let {x} = || {some()}; {x}() }}",
            lambda: f"{{ let {x} = {b}; let {y} = move || {{ let _ = {x}; {some()} }}; {y}() }}",
            lambda: f"{{ for {x} in 0..2usize {{ if {x} == n.len % 2 {{ return {some()} }} }}; {some()} }}",
            lambda: f"{{ let {x} = Lock.new({some()}); {x}.end() }}",
            lambda: f"{{ var {x} = {some()}; if {test()} {{ {x} = {some()} }}; {x} }}",
            lambda: f"(Some({some()}) else {{ return {some()} }})",
            lambda: f"Box.new({some()}).unbox()",
            lambda: f"Some({some()}).map(|{x}| {x}) else {{ {some()} }}",
            lambda: f"Some(n).map(|n| {some()}) else {{ {some()} }}",
            lambda: f"{{ let {x} = Lock.new({some()}); {x}.read(|{y}| {y}.clone()) }}",
            lambda: f"{{ let {x} = Lock.new(0usize); {x}.change(|mut {y}| {{ {y} += 1; {some()} }}) }}",
            lambda: f"threads(|mut {x}| {{ {x}.start(|| {{ provide Alloc = Heap {{}}; let {y} = {b}; }}); {some()} }})",
            lambda: f"{{ let {x} = Lock.new({some()}); threads(|mut {y}| {{ {y}.start(|| {{ {x}.change(|mut v| {{ v = {some()} }}) }}) }}); {x}.end() }}",
        ]
        own += {
            "S": [
                lambda: f"boxed({self.text(d)}).unbox()", lambda: f"boxed({self.text(d)}).contents().clone()", lambda: f"boxed_item({self.text(d)}).name", lambda: f"boxed_item({self.text(d)}).unbox().name",
                lambda: f"tried({self.text(d)}) catch {{ Bad.Named({x}) => {x}, Bad.Short => {S()} }}", lambda: f"tried({self.text(d)}) else {{ {S()} }}", lambda: f"tried({self.text(d)}) catch {{ _ => {S()} }}",
                lambda: f"match shape({self.text(d)}) {{ Shape.Text({x}) => {x}, Shape.Two(_, {x}) => made({x}[0]), Shape.Empty => {S()} }}", lambda: f"match shape({self.text(d)}) {{ Shape.Two({x}, _) => {x}, _ => {S()} }}",
                lambda: f"hidden({self.text(d)}).made_name()", lambda: f"hidden({self.text(d)}).take()", lambda: f"each({L()}).last() else {{ {S()} }}", lambda: f"each({L()}).skip(1).next() else {{ {S()} }}",
                lambda: f"deeper({self.text(d)}, 2).next() else {{ {S()} }}", lambda: f"map_of({self.text(d)}).remove(\"k\") else {{ {S()} }}", lambda: f"{L()}.into_iter().last() else {{ {S()} }}",
                lambda: f"{L()}.swap_remove(0)", lambda: f"{L()}.remove(1)", lambda: f"[{L()}, {L()}][1].remove(0)", lambda: f"{I()}.all.pop() else {{ {S()} }}", lambda: f"{L()}.iter().map(|{x}| made({x})).last() else {{ {S()} }}",
                lambda: f"{L()}.join(\"-\")", lambda: f"{{ let Item {{ name, .. }} = {I()}; name }}", lambda: f"{{ let {x} = {L()}; {x}.iter().map(|{y}| {y}.clone()).max() else {{ {S()} }} }}",
                lambda: f"if [{O()}, {O()}][1] is Some({x}) {{ {x} }} else {{ {S()} }}", lambda: f"match [{P()}, {P()}][1] {{ ({x}, _) => {x} }}", lambda: f"match {A()}[1] {{ Item {{ name, .. }} => name }}",
                lambda: f"match {L()}[1] {{ {x} => {x} }}", lambda: f"match {L()}[1] {{ move {x} => {x} }}", lambda: f"[{P()}, {P()}][0].0", lambda: f"[{O()}, {O()}][0] else {{ {S()} }}", lambda: f"{L()}[1..][0]",
                lambda: f"[boxed({self.text(d)}), Box.new({S()})][1].unbox()", lambda: f"[hidden(n), hidden({self.text(d)})][1].take()", lambda: f"{{ let {x} = [hidden(n), hidden({self.text(d)})]; {x}[1].made_name() }}",
                lambda: f"{{ let {x}: any Named = {I()}; {x}.take() }}", lambda: f"{{ let {x} = {L()}; let {y} = |i: usize| {x}[i].clone(); {y}(1) }}", lambda: f"{{ let {x} = {S()}; let {y} = move || {x}; {y}() }}",
                lambda: f"{{ let {x} = Keeps {{ f: move |s: str| made(s) }}; ({x}.f)({V()}) }}", lambda: f"{{ let {x} = {S()}; [{x}.as_str(), {V()}].join(\"+\") }}", lambda: f"picks({L()}, |{x}| {x}.len > 1) else {{ {S()} }}",
                lambda: f"{{ var {x} = {L()}; let {y} = {x}.pop() else {{ {S()} }}; {x}.clear(); {y} }}", lambda: f"{{ var {x} = {L()}; {x}.retain(|{y}| {y}.len > 3); {x}.join(\"\") }}",
                lambda: f"({S()}, 1).0", lambda: f"{{ let ({x}, _) = ({S()}, {L()}); {x} }}",
                lambda: f"{{ let [{x}, _] = [{S()}, {S()}]; {x} }}",
                lambda: f"({S()}, {S()}).1", lambda: f"(({S()}, 1), {S()}).0.0", lambda: f"{{ var {x} = {L()}; {x}[1] = {S()}; {x}.swap_remove(1) }}", lambda: f"{{ var {x} = {I()}; {x}.name = {S()}; {x}.name }}",
                lambda: f"{{ var {x} = String.new(); for {y} in {L()} {{ {x}.push_str({y}) }}; {x} }}",
            ],
            "V": [
                lambda: f"boxed({self.text(d)}).contents()", lambda: f"boxed_item({self.text(d)}).contents().name", lambda: f"boxed_item({self.text(d)}).name", lambda: f"hidden({self.text(d)}).name()", lambda: f"views({L()}).last() else {{ {V()} }}",
                lambda: f"tried({self.text(d)}) else {{ {V()} }}", lambda: f"{V()}[..n.len - 1]", lambda: f"{L()}[1..][0]", lambda: f"{A()}[1..][0].name", lambda: f"map_of({self.text(d)}).values().next() else {{ {V()} }}",
                lambda: f"match shape({self.text(d)}) {{ Shape.Text({x}) => {x}.as_str(), _ => {V()} }}", lambda: f"{{ let {x} = hidden({self.text(d)}); {x}.name() }}", lambda: f"{{ let {x} = Lock.new({S()}); {x}.read(|{y}| {y}.as_str()) }}",
                lambda: f"{{ let {x} = Ref.new({V()}); {x}.set({V()}); {x}.get() }}", lambda: f"{{ let {x} = Ref.new(\"r\"); let {y} = {S()}; {x}.set({y}); {x}.get() }}", lambda: f"views({L()}).filter(|{x}| {x}.len > 1).next() else {{ {V()} }}",
                lambda: f"{{ var {x} = \"v\"; for {y} in {L()}.iter() {{ {x} = {y} }}; {x} }}", lambda: f"{{ var {x}: Vec<str> = []; {x}.push({V()}); {x}[0] }}", lambda: f"({V()}, {S()}).0",
            ],
            "L": [
                lambda: f"tried_list({self.text(d)}) else {{ {L()} }}", lambda: f"boxed_item({self.text(d)}).unbox().all", lambda: f"match shape({self.text(d)}) {{ Shape.Two(_, {x}) => {x}, _ => {L()} }}",
                lambda: f"{L()}.split_off(1)", lambda: f"{L()}.drain(0, 2)", lambda: f"each({L()}).collect()", lambda: f"{L()}.iter().map(|{x}| made({x})).collect()", lambda: f"deeper({self.text(d)}, 1).collect()",
                lambda: f"{{ var {x} = {L()}; {x}.push({S()}); {x} }}", lambda: f"{{ var {x}: Vec<String> = []; for {y} in {L()}.into_iter() {{ {x}.push(move {y}) }}; {x} }}", lambda: f"{{ var {x} = {L()}; {x}.append(mut {L()}); {x} }}",
                lambda: f"{{ var {x} = {I()}; {x}.all = {L()}; {x}.all }}",
            ],
            "I": [lambda: f"boxed_item({self.text(d)}).unbox()", lambda: f"{{ var {x} = {I()}; {x}.name = {S()}; {x} }}", lambda: f"{A()}.swap_remove(1)", lambda: f"{{ var {x} = {A()}; {x}[1].name = {S()}; {x}.remove(1) }}"],
            "P": [lambda: f"{{ let {x} = {S()}; (move {x}, 5) }}", lambda: f"(tried({self.text(d)}) else {{ {S()} }}, 4)"],
            "O": [
                lambda: f"map_of({self.text(d)}).remove(\"k\")", lambda: f"(Some(tried({self.text(d)})) catch {{ _ => {O()} }})", lambda: f"{O()}.filter(|{x}| {x}.len > 1)", lambda: f"{O()}.map(|{x}| made({x}))", lambda: f"{O()}.or_try({O()})",
                lambda: f"{{ var {x} = {O()}; {x}.take() }}", lambda: f"each({L()}).last()", lambda: f"if {O()} is Some({x}) {{ Some(move {x}) }} else {{ {O()} }}", lambda: f"{{ let {x} = {O()}?; Some(move {x}) }}",
            ],
            "A": [lambda: f"{{ var {x} = {A()}; {x}.push({I()}); {x} }}", lambda: f"{A()}.iter().map(|{x}| {x}.clone()).collect()", lambda: f"{{ var {x} = {A()}; {x}[0] = {I()}; {x} }}"],
        }[kind]
        if self.one is not None:
            all_of, self.one = own + both, None
            self.of = len(all_of)
            return all_of[self.at % len(all_of)]()
        made = r.choice(own if r.random() < 0.72 else both)()
        return f"({made})" if " else {" in made and made[0] not in "({" and r.random() < 0.8 else made

    def shown(self, x, kind):
        return {"S": f"{{{x}}}", "V": f"{{{x}}}", "L": f"{{{x}:?}}", "I": f"{{{x}.name}} {{{x}.all:?}}", "P": f"{{{x}:?}}", "O": f"{{{x}:?}}", "A": f"{{{x}.len}}{{{x}[0].name}}{{{x}[2].all:?}}"}[kind]

    def program(self, kind=None):
        r = self.r
        inlined = lambda: r.choice(["", "@noinline\n"])
        head = HEAD
        for k in "abcdefghij":
            head = head.replace(f"{{{k}}}fn", inlined() + "fn", 1)
        kind = kind or r.choice("SSSVVVLIPO")
        type_of = {"S": "String", "V": r.choice(["str", "str from n", "str from (n, Alloc)", "str from Alloc"]), "L": "Vec<String>", "I": "Item", "P": "(String, usize)", "O": "String?", "A": "Vec<Item>"}
        d = r.choice([1, 2, 2, 3]) if self.at is None else 1
        value = self.make(kind, d)
        how = r.choice([0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13])
        memory = r.choice(["    provide Alloc = Heap {}\n"] * 4 + ["    provide Alloc = Arena {}\n", ""])
        body, main = "", ""
        show = self.shown("a", kind)
        if how <= 2:
            body = f"{inlined()}fn f(n: str) -> {type_of[kind]} needs Alloc {{ {value} }}\n"
            main = f"let a = f(\"ab\")\n    let b = f(\"cde\")\n    noise(3)\n    Out.println(\"{show}\")\n    Out.println(\"{self.shown('b', kind)}\")"
        elif how == 3:
            main = f"let n = \"abc\"\n    let a = {value}\n    noise(3)\n    Out.println(\"{show}\")"
        elif how == 4:
            chain = r.choice(["", ".skip(1)", ".take(2)", ".filter(|_| true)"])
            main = f"for a in [\"ab\", \"cde\", \"f\"].iter().map(|n| {value}){chain} {{ noise(1); Out.println(\"{show}\") }}"
        elif how == 5:
            keep = {"V": "str", "S": r.choice(["str", "String"]), "L": "Vec<String>", "I": "Item", "P": "(String, usize)", "O": "String?", "A": "Vec<Item>"}[kind]
            inner = r.choice(["", "", "provide Alloc = Heap {}; ", "provide Alloc = Arena {}; "])
            main = f"var kept: Vec<{keep}> = []\n    for n in [\"ab\", \"cde\", \"f\"] {{ {inner}kept.push({value}) }}\n    noise(3)\n    for a in kept.iter() {{ Out.println(\"{show}\") }}"
        elif how >= 7:
            plain = {"S": "String", "V": "str", "L": "Vec<String>", "I": "Item", "P": "(String, usize)", "O": "String?", "A": "Vec<Item>"}[kind]
            other = self.make(kind, d)
            b = self.shown("b", kind)
            tell = f"noise(3); Out.println(\"{show}\"); Out.println(\"{b}\")"
            line = r.choice(["", "provide Alloc = Heap {}; ", "provide Alloc = Arena {}; "])
            if how == 7:
                body = f"{inlined()}fn g(n: str) -> Iter<{plain}{' from n' if kind == 'V' and r.random() < 0.5 else ''}> needs Alloc {{ yield {value}; if n.len > 2 {{ yield {other} }}; noise(1) }}\n"
                main = r.choice([f"for a in g(\"cde\") {{ noise(1); Out.println(\"{show}\") }}", f"let all = g(\"cde\").collect()\n    noise(2)\n    for a in all.iter() {{ Out.println(\"{show}\") }}", f"var it = g(\"cde\"); let a = it.next(); let b = it.next(); noise(2); Out.println(\"{{a.is_some()}} {{b.is_some()}}\")"])
            elif how == 8:
                main = f"let f = {r.choice(['', 'move '])}|n: str| {value}\n    let a = f(\"ab\")\n    let b = f(\"cde\")\n    {tell}"
            elif how == 9:
                body = f"{inlined()}fn twice<T>(f: fn(str) -> T, n: str) -> (T, T) {{ let a = f(n); let b = f(\"cde\"); (move a, move b) }}\n"
                main = f"let (a, b) = twice(|n| {value}, \"ab\")\n    {tell}"
            elif how == 10:
                main = f"let n = \"abc\"\n    let t = Io.spawn(|| {value})\n    let b = {other}\n    let a = Io.wait(move t)\n    {tell}"
            elif how == 11:
                main = f"let n = \"abc\"\n    var a = {value}\n    for n in [\"ab\", \"cde\", \"f\"] {{ {line if r.random() < 0.3 else ''}noise(1); a = {other}; Out.println(\"{show}\") }}\n    noise(1)\n    Out.println(\"{show}\")"
            elif how == 12:
                main = f"let keep = Keeps {{ f: |n: str| {value} }}\n    let a = (keep.f)(\"ab\")\n    let b = (keep.f)(\"cde\")\n    {tell}"
            else:
                body = f"{inlined()}fn f(n: str, given: {plain}) -> {type_of[kind]} needs Alloc {{ if n.len > 2 {{ return {value} }}; {other} }}\n{inlined()}fn h(n: str) needs Alloc, Out {{ {line}let a = f(n, {value}); let b = f(\"cde\", a); {tell} }}\n"
                main = "h(\"ab\"); h(\"cde\")"
        else:
            body = f"{inlined()}fn f(n: str) -> usize needs Alloc, Out {{ let a = {value}; noise(2); Out.println(\"{show}\"); noise(1) }}\n"
            main = "let k = f(\"ab\") + f(\"cde\")\n    Out.println(\"{k}\")"
        return f"{head}{body}fn main() needs Out{', Io' if 'Io.' in main else ''}{'' if memory else ', Alloc'} {{\n{memory}    {main}\n}}\n"


NONE = '"none"'


class Chains:
    def __init__(self, r):
        self.r, self.n = r, 0

    def name(self):
        self.n += 1
        return f"x{self.n}"

    def rest(self, t):
        return f"({t()}).to_string()" if self.r.random() < 0.75 else t()

    def test(self, v, u):
        r = self.r
        return r.choice([f"{r.choice(v)}.len > {r.randrange(1, 6)}", f"{r.choice(v)}.len % 2 == 0"] + [f"{x} % 2 == {r.randrange(2)}" for x in u])

    def text(self, d, v, u):
        r = self.r
        t, rest = lambda: self.text(d - 1, v, u), self.rest
        x = r.choice(v)
        leaf = [
            lambda: '"lit"', lambda: '"lit"', lambda: '""', lambda: x, lambda: x, lambda: f'"<{{{x}}}>"', lambda: f'"<{{{x}}}>"', lambda: f'"{{{x}}}{{{r.choice(v)}}}"', lambda: f"made({x})", lambda: f"{x}.trim()",
            lambda: f"{x}.to_string()", lambda: f'"{{{r.choice(u)}}}"' if u else x, lambda: f'"{{{x}:>9}}"', lambda: f"{x}[1..]" if r.random() < 0.3 else x,
        ]
        if d <= 0:
            return r.choice(leaf)()
        a, b = self.name(), self.name()
        deep = [
            lambda: f"if {self.test(v, u)} {{ {t()} }} else {{ {t()} }}", lambda: f"if {self.test(v, u)} {{ {t()} }} else {{ {t()} }}", lambda: f"if {self.test(v, u)} {{ \"lit\" }} else {{ {t()} }}",
            lambda: f"{{ if {self.test(v, u)} {{ return {t()} }}; {t()} }}", lambda: f"{{ if {self.test(v, u)} {{ return \"early\" }}; {t()} }}", lambda: f"match {x}.len {{ 1 => {t()}, 2 => \"two\", _ => {t()} }}",
            lambda: f"{{ let {a} = {t()}; {self.text(d - 1, v + [a], u)} }}", lambda: f"{{ let {a} = {t()}; if {self.test([a], u)} {{ return {a} }}; {self.text(d - 1, v + [a], u)} }}",
            lambda: f"{{ let {a} = {t()}; {a} }}", lambda: f"{{ var {a} = {t()}; if {self.test(v, u)} {{ {a} = {t()} }}; {a} }}", lambda: f'"[{{{t()}}}]"', lambda: f'"{{{t()}}}-{{{t()}}}"',
            lambda: f"calls(|| {t()})", lambda: f"calls(|| {{ if {self.test(v, u)} {{ return {t()} }}; {t()} }})", lambda: f"(Some({x}).map(|{a}| {self.text(d - 1, v + [a], u)}) else {{ {rest(t)} }})",
            lambda: f"(maybe({x}) else {{ {rest(t)} }})", lambda: f"pick({t()}, {t()})", lambda: f"same({t()})", lambda: f"({t()}, 1).0", lambda: f"[{t()}, {t()}].join(\"+\")", lambda: f"({t()}).trim()", lambda: f"({t()}).to_string()",
            lambda: f"{{ let {a} = |{b}: str| {self.text(d - 1, v + [b], u)}; {a}({x}) }}", lambda: f"{{ {r.choice(['provide Alloc = Heap {}; ', 'provide Alloc = Arena {}; '])}{t()} }}",
        ]
        return r.choice(deep)() if r.random() < 0.55 else self.ends(d - 1, v, u)

    def source(self, d, v, u):
        r = self.r
        x = r.choice(v)
        return r.choice([
            lambda: ('["ab", "cde", "f", "ghij"].iter()', "V"), lambda: ('["ab", "cde", "f", "ghij"].iter()', "V"), lambda: (f"[{x}, \"k-l\", {x}].iter()", "V"), lambda: (f"list({x}).iter()", "V"), lambda: (f"list({x}).into_iter()", "V"),
            lambda: (f"gives({x})", "V"), lambda: (f"{x}.split('-')", "V"), lambda: ("[1usize, 2, 3, 4].iter()", "N"), lambda: ("(0..4usize)", "N"), lambda: (f"each(list({x}))", "V"), lambda: (f"deeper({x}, 2)", "V"),
            lambda: (f"[{self.text(d - 1, v, u)}, {self.text(d - 1, v, u)}].iter()", "V"), lambda: (f"items({x}).iter().map(|i| i.name)", "V"),
        ])()

    def closure(self, kind, body):
        x, y = self.name(), self.name()
        if kind == "V":
            return f"|{x}| {body([x], [])}"
        if kind == "N":
            return f"|{x}| {body([], [x])}"
        return f"|({x}, {y})| {body([x], [y])}" if kind == "P" else f"|({y}, {x})| {body([x], [y])}"

    def chain(self, d, v, u):
        r = self.r
        e, kind = self.source(d, v, u)
        for k in range(r.choice([1, 1, 2, 2, 3])):
            new = lambda a, b: self.text(d - 1, a + v if r.random() < 0.6 else a or v, b + u)
            test = lambda a, b: self.test(a or v, b)
            x = self.name()
            to = r.choice(["map"] * 5 + ["filter", "filter", "filter_map", "flat_map", "pairs", "enumerate", "take", "skip", "take_while", "skip_while", "step_by", "chain", "zip", "inspect", "scan", "dedup", "again", "peekable", "maybe"]) if k else r.choice(["map"] * 6 + ["filter_map", "pairs", "flat_map", "filter"])
            if to == "map":
                e, kind = f"{e}.map({self.closure(kind, new)})", "V"
            elif to == "filter":
                e = f"{e}.filter({self.closure(kind, test)})"
            elif to in ("take_while", "skip_while"):
                e = f"{e}.{to}({self.closure(kind, test)})"
            elif to == "filter_map":
                e, kind = f"{e}.filter_map({self.closure(kind, lambda a, b: f'if {test(a, b)} {{ Some({new(a, b)}) }} else {{ None }}')})", "V"
            elif to == "flat_map":
                e, kind = f"{e}.flat_map({self.closure(kind, lambda a, b: r.choice([f'list({r.choice(a or v)}).into_iter()', f'gives({r.choice(a or v)})', f'[1usize, 2].iter().map(|{x}| {new(a, b + [x])})', f'gives({new(a, b)})']))})", "V"
            elif to == "pairs":
                e, kind = f"{e}.map({self.closure(kind, lambda a, b: f'({new(a, b)}, {(a or v)[0]}.len)')})", "P"
            elif to == "enumerate" and kind == "V":
                e, kind = f"{e}.enumerate()", "E"
            elif to in ("take", "skip", "step_by"):
                e = f"{e}.{to}({r.randrange(1, 4)})"
            elif to == "chain" and kind == "V":
                e = f"{e}.chain({r.choice([lambda: 'list(' + v[0] + ').iter()', lambda: '[' + v[0] + '].iter()', lambda: '[1usize, 2].iter().map(|' + x + '| ' + new([], [x]) + ')'])()})"
            elif to == "zip" and kind == "V":
                e, kind = f"{e}.zip([4usize, 5, 6].iter())", "P"
            elif to == "inspect" and kind == "V":
                e = f"{e}.inspect(|{x}| {{ let _ = {x}.len }})"
            elif to == "scan" and kind == "V":
                e, kind = f"{e}.scan(0usize, |mut s, {x}| {{ s += {x}.len; Some({new([x], [])}) }})", "V"
            elif to == "dedup" and kind == "V":
                e = f"{e}.dedup()"
            elif to == "peekable" and kind == "V":
                e = f"{e}.peekable()"
            elif to == "again" and kind == "V":
                e = f"{e}.collect().{r.choice(['iter', 'into_iter'])}()"
        return e, kind

    def ends(self, d, v, u):
        r = self.r
        e, kind = self.chain(d, v, u)
        if kind != "V":
            new = lambda a, b: self.text(d - 1, a or v, b)
            e = f"{e}.map({self.closure(kind, new)})" if r.random() < 0.7 else f"{e}.map({self.closure(kind, lambda a, b: chr(34) + '{' + (a + b)[0] + '}{' + (a + b)[-1] + '}' + chr(34))})"
        x, y, z = self.name(), self.name(), self.name()
        t, rest = lambda *a: self.text(d - 1, v + list(a), u), self.rest
        only = lambda *a: self.text(d - 1, list(a), u)
        test = lambda: self.test([x], [])
        out = r.choice([
            lambda: f"{e}.join(\",\")", lambda: f"{e}.join(\",\")", lambda: f"{e}.collect().join(\"+\")", lambda: f"{e}.{r.choice(['last', 'first', 'next', 'max', 'min'])}() else {{ {rest(t)} }}", lambda: f"{e}.nth(1) else {{ {rest(lambda: NONE)} }}",
            lambda: f"{e}.find(|{x}| {test()}) else {{ {rest(t)} }}", lambda: f"{e}.max_by_key(|{x}| {x}.len) else {{ {rest(t)} }}", lambda: f"{e}.min_by(|{x}, {y}| {x}.len.cmp({y}.len)) else {{ {rest(t)} }}",
            lambda: f"{e}.reduce(|{x}, {y}| \"{{{x}}}{{{y}}}\") else {{ {rest(t)} }}", lambda: f"{e}.reduce(|{x}, {y}| if {x}.len > {y}.len {{ {x} }} else {{ {y} }}) else {{ {rest(t)} }}", lambda: f"{e}.fold(\"\".to_string(), |{x}, {y}| \"{{{x}}}{{{y}}}\".to_string())",
            lambda: f"{e}.fold(\"\", |{x}, {y}| {only(x, y)})", lambda: f"{e}.fold({t()}, |{x}, {y}| if {y}.len > 3 {{ {only(x, y)} }} else {{ {x} }})",
            lambda: f"{{ let ({x}, {y}) = {e}.partition(|{z}| {z}.len > {r.randrange(1, 5)}); \"{{{x}.join(\"+\")}}/{{{y}.join(\"-\")}}\" }}", lambda: f"{{ let ({x}, _) = {e}.partition(|{z}| {z}.len > 2); {x}.first() else {{ {rest(t)} }} }}",
            lambda: f"{{ var {y} = \"none\"; for {x} in {e} {{ {y} = {x} }}; {y} }}", lambda: f"{{ var {y} = String.new(); for {x} in {e} {{ {y}.push_str({only(x)}) }}; {y} }}", lambda: f"{{ for {x} in {e} {{ if {test()} {{ return {only(x)} }} }}; {t()} }}",
            lambda: f"{{ let {y} = {e}.collect(); \"{{{y}.len}}{{{y}:?}}\" }}", lambda: f"{{ var {y} = {e}.collect(); {y}.sort(); {y}.join(\".\") }}", lambda: f"{{ let {y} = {e}.collect(); {y}[0] }}", lambda: f"{{ let {y} = {e}.collect(); {y}.iter().map(|{x}| {only(x)}).join(\"_\") }}",
            lambda: f"match {e}.next() {{ Some({x}) => {t(x)}, None => {t()} }}", lambda: f"if {e}.last() is Some({x}) {{ {t(x)} }} else {{ {t()} }}", lambda: f"match {e}.max() {{ Some({x}) if {test()} => {x}, Some({x}) => {only(x)}, None => \"none\" }}",
            lambda: f"{{ let Some({x}) = {e}.next() else {{ return {t()} }}; {t(x)} }}", lambda: f"{{ var {y} = {e}; let {x} = {y}.next() else {{ {rest(t)} }}; let {z} = {y}.next() else {{ {rest(lambda: NONE)} }}; \"{{{x}}}{{{z}}}\" }}",
            lambda: f"\"{{{e}.count()}}\"", lambda: f"\"{{{e}.any(|{x}| {test()})}}{{{e}.all(|{x}| {test()})}}\"", lambda: f"\"{{{e}.map(|{x}| {x}.len).sum()}}\"", lambda: f"\"{{{e}.position(|{x}| {test()}) else {{ 9 }}}}\"", lambda: f"\"{{{e}.contains(\"lit\")}}\"",
            lambda: f"{e}.chunks(2).map(|{x}| {x}.join(\"&\")).join(\"|\")", lambda: f"{{ let {y}: Vec<{r.choice(['str', 'String'])}> = {e}.collect(); {y}.last() else {{ {rest(t)} }} }}", lambda: f"(Some({e}.next()?) else {{ {rest(t)} }})" if r.random() < 0.2 else f"{e}.last() else {{ {rest(t)} }}",
        ])()
        return f"({out})" if " else {" in out and out[0] not in "({" else out

    def program(self):
        r = self.r
        inlined = lambda: r.choice(["", "@noinline\n"])
        head = HEAD
        for k in "abcdefghij":
            head = head.replace(f"{{{k}}}fn", inlined() + "fn", 1)
        d = r.choice([1, 1, 1, 2, 2, 3])
        value = lambda of="str": f"({self.ends(d, ['n'], [])}).to_string()" if of.endswith("String") else self.ends(d, ["n"], [])
        memory = r.choice(["    provide Alloc = Heap {}\n"] * 3 + ["    provide Alloc = Arena {}\n", ""])
        inner = r.choice(["", "", "provide Alloc = Heap {}; ", "provide Alloc = Arena {}; "])
        body, main = "", ""
        kind = r.choice(["String"] * 5 + ["str", "str from n", "str from (n, Alloc)", "str from Alloc"])
        how = r.randrange(9)
        if how <= 1:
            body = f"{inlined()}fn f(n: str) -> {kind} needs Alloc {{ {value(kind)} }}\n"
            main = "let a = f(\"ab\")\n    let b = f(\"c-de\")\n    noise(3)\n    Out.println(\"{a}\")\n    Out.println(\"{b}\")"
        elif how == 2:
            main = f"for n in [\"ab\", \"c-de\", \"f\"] {{ {inner}let a = {value()}; noise(2); Out.println(\"{{a}}\") }}"
        elif how == 3:
            main = f"for n in [\"ab\", \"c-de\", \"f\"] {{ {inner}Out.println({value()}); Out.println(\"{{{value()}}} {{noise(1)}}\") }}"
        elif how == 4:
            of = r.choice(["str", "String", "String"])
            main = f"let n = \"c-de\"\n    var kept: Vec<{of}> = []\n    for n in [\"ab\", \"c-de\", \"f\"] {{ {inner}kept.push({value(of)}) }}\n    noise(3)\n    let last = {value()}\n    Out.println(\"{{kept:?}} {{last}}\")"
        elif how == 5:
            of = r.choice(["String", "String", "str"])
            body = f"{inlined()}fn g(n: str) -> Iter<{of}>{' from n' if of == 'str' and r.random() < 0.7 else ''} needs Alloc {{ yield {value(of)}; if n.len > 2 {{ yield {value(of)} }}; noise(1) }}\n"
            main = r.choice(["for a in g(\"c-de\") { noise(1); Out.println(\"{a}\") }", "let all = g(\"c-de\").collect()\n    noise(2)\n    Out.println(\"{all:?}\")", "Out.println(g(\"c-de\").map(|a| \"({a})\").join(\";\"))"])
        elif how == 6:
            main = f"let f = {r.choice(['', 'move '])}|n: str| {value()}\n    let a = f(\"ab\")\n    let b = f(\"c-de\")\n    noise(3)\n    Out.println(\"{{a}} {{b}}\")"
        elif how == 7:
            body = f"{inlined()}fn f(n: str) -> usize needs Alloc, Out {{ {inner}let a = {value()}; {{ provide Alloc = {r.choice(['Heap', 'Arena'])} {{}}; let b = {value()}; noise(1); Out.println(\"{{a}} {{b}}\") }}; noise(1) }}\n"
            main = "let k = f(\"ab\") + f(\"c-de\")\n    Out.println(\"{k}\")"
        else:
            body = f"{inlined()}fn f(n: str) -> Item needs Alloc {{ Item {{ name: ({value()}).to_string(), all: [\"{{{value()}}}\".to_string()], n: ({value()}).len }} }}\n"
            main = "let a = f(\"ab\")\n    let b = f(\"c-de\")\n    noise(3)\n    Out.println(\"{a.name} {a.all:?} {a.n} {b.name} {b.all:?} {b.n}\")"
        return f"{head}{body}fn main() needs Out{'' if memory else ', Alloc'} {{\n{memory}    {main}\n}}\n"


ALONE = [(kind, at) for kind in "SVLIPOA" for at in range(80)]


def program_of(seed, n):
    r = random.Random(f"{seed}/{n}")
    if r.random() < CHAINS:
        return Chains(r).program()
    if n >= len(ALONE):
        return Forms(r).program()
    forms = Forms(r, ALONE[n][1])
    text = forms.program(ALONE[n][0])
    return text if ALONE[n][1] < forms.of else Forms(r).program()


def main():
    if len(sys.argv) < 2:
        sys.exit("usage: given_back.py COMPILER [SECONDS] [SEED] [OLDER_COMPILER]")
    new = os.path.abspath(sys.argv[1])
    seconds = int(sys.argv[2]) if len(sys.argv) > 2 else 60
    seed = int(sys.argv[3]) if len(sys.argv) > 3 else int(time.time())
    old = sys.argv[4] if len(sys.argv) > 4 else None
    KEEP.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix="dream-given-back-") as home:
        home = pathlib.Path(home)
        filling = compiler_that_fills(new, home / "filling")
        (home / "first.dream").write_text("fn main() {}\n")
        for compiler in [filling, new]:
            subprocess.run([compiler, "check", str(home / "first.dream")], env={**os.environ, "DREAM_WAITS_FOR_STD": "1"}, capture_output=True)
        judge = since.Judge(new, new, home, None)
        ends, counts, kinds, lock = time.time() + seconds, collections.Counter(), collections.Counter(), threading.Lock()

        def verdict(path):
            first = judge.ran(filling, "--debug", path, since.LONGEST)
            if first[0] == "refuses":
                code = re.search(rb"error[ \[](E\d+)\]?", first[2])
                return f"refused {code[1].decode() if code else ''}", None
            ways = {"filled": first} | {mode: judge.ran(new, mode, path, since.LONGEST) for mode in MODES}
            same = len({w[:2] for w in ways.values()}) == 1
            if same and first[0] == 101 and b"panic: twice" not in first[2]:
                return "stops by itself", None
            if first[0] != 0 or bytes([FILLED]) in first[1] or "\ufffd".encode() in first[1]:
                return "READS WHAT WAS GIVEN BACK", ways
            return ("right", None) if same else ("DIFFERS", ways)

        def work(k):
            n = k
            while time.time() < ends:
                path = home / f"p{k}.dream"
                text = program_of(seed, n)
                if WITHOUT and re.search(WITHOUT, text[text.index("    k\n}\n"):]):
                    n += since.JOBS
                    continue
                path.write_text(text)
                how, ways = verdict(path)
                before = ""
                if old and CHAINS and (how == "right" or how.startswith("refused")):
                    told = judge.ran(old, "--debug", path, since.LONGEST)
                    if how != "right" and told[0] == 0:
                        how, ways = f"NEWLY {how}", {"older": told}
                    elif how == "right" and told[0] == 0 and told[:2] != judge.ran(new, "--debug", path, since.LONGEST)[:2]:
                        how, ways = "DIFFERS FROM THE OLDER", {"older": told}
                    elif how == "right" and told[0] == "refuses":
                        how = "right, the older compiler refuses"
                if ways and old and "older" not in ways:
                    told = judge.ran(old, "--debug", path, since.LONGEST)
                    code = re.search(rb"error[ \[](E\d+)\]?", told[2]) if told[0] == "refuses" else None
                    before = f", the older compiler {'refuses with ' + code[1].decode() if code else 'accepts'}"
                with lock:
                    counts[how] += 1
                    if ways:
                        kinds[how + before] += 1
                        if kinds[how + before] <= 40:
                            kept = KEEP / f"{seed}_{n}.dream"
                            kept.write_text(text)
                            print(f"{how}{before}: {kept}\n" + "\n".join(f"    {w}: {g[0]} {g[1][:150] if isinstance(g[1], bytes) else g[1]} {g[2][-150:]}" for w, g in ways.items()), flush=True)
                n += since.JOBS

        with cf.ThreadPoolExecutor(since.JOBS) as pool:
            list(pool.map(work, range(since.JOBS)))
        print(f"seed {seed}:", dict(counts.most_common()))
        for kind, n in kinds.most_common():
            print(n, kind)
        sys.exit(bool(kinds))


if __name__ == "__main__":
    main()
