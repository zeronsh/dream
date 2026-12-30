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
os.environ.setdefault("DREAM_VERIFY", "1")

ROOT = since.ROOT
KEEP = pathlib.Path(os.environ.get("DREAM_FUZZ_KEEP") or ROOT / "target/given_back")
KNOWN = {"A": 'Out.println("A")', "165": 'Out.println("{p.load()}")', "given back twice": "Alloc.free(p, 24, 8)"}
MODES = ["--debug", "-O"]
PROGRAMS = int(os.environ.get("PROGRAMS") or sys.maxsize)
WAYS = float(os.environ.get("WAYS") or 0.5)
WITHOUT = os.environ.get("CASES_WITHOUT")
CHAINS = float(os.environ.get("CHAINS") or 0)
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
    filling = folder / pathlib.Path(compiler).name
    filling.write_text(f'#!/bin/sh\nDREAM_CLOSES=always exec "{compiler}" "$@"\n')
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
        self.r, self.n, self.held = r, 0, []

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
        if self.held and r.random() < 0.7:
            h, y = self.held.pop(), self.name()
            return r.choice([f"{h}.into_iter()", f"{h}.into_iter()", f"{h}.iter()", f"each(move {h})", f"{{ var {y} = {h}.into_iter(); let _ = {y}.next(); {y} }}", f"[move {h}, list({x})].into_iter().flat_map(|{y}| {y}.into_iter())", f"items_of(move {h}).all.into_iter()"]), "V"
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
        how = r.randrange(12)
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
        elif how >= 9:
            self.held = ["own1", "own2", "own3"]
            made = "; ".join(f"let {h}: Vec<String> = {r.choice(['list(n)', 'list(n)', '[made(n), made(n)]', 'list(n).into_iter().collect()'])}" for h in self.held)
            below = f"provide Alloc = {r.choice(['Heap', 'Arena', 'Arena'])} {{}}"
            again = lambda: r.choice(["", "", ".map(|t| t)", ".filter(|t| t.len > 2)", ".take(1)", ".skip(1)", ".map(|t| \"{t}!\".to_string())", ".enumerate().map(|p| p.1)", ".chain(list(n).into_iter())"])
            gone = f"let z: Vec<String> = {self.held.pop()}.into_iter(){again()}{again()}.collect(); " if r.random() < 0.6 else "let z = 1; "
            uses = f"{gone}let a = {value()}; let b = {value(r.choice(['str', 'String']))}; noise(1); let c = {value()}; Out.println(\"{{a}} {{b}} {{c}} {{z:?}}\"); noise(2)"
            uses = r.choice([f"{{ {below}; {uses} }}", f"{{ {below}; {uses} }}", f"{below}; {uses}", f"loop {{ {below}; {uses}; break }}", f"if n.len < 9 {{ {below}; {uses} }}"])
            body = f"fn items_of(move all: Vec<String>) -> Item needs Alloc {{ Item {{ name: made(\"i\"), all: move all, n: 1 }} }}\n{inlined()}fn f(n: str) -> usize needs Alloc, Out {{ {made}; {uses}; noise(1) }}\n"
            main = "let k = f(\"ab\") + f(\"c-de\")\n    noise(2)\n    Out.println(\"{k}\")"
        else:
            body = f"{inlined()}fn f(n: str) -> Item needs Alloc {{ Item {{ name: ({value()}).to_string(), all: [\"{{{value()}}}\".to_string()], n: ({value()}).len }} }}\n"
            main = "let a = f(\"ab\")\n    let b = f(\"c-de\")\n    noise(3)\n    Out.println(\"{a.name} {a.all:?} {a.n} {b.name} {b.all:?} {b.n}\")"
        return f"{head}{body}fn main() needs Out{'' if memory else ', Alloc'} {{\n{memory}    {main}\n}}\n"


WAYS_HEAD = """fn small(k: usize) -> usize? { if k == 1 { None } else { Some(k + 1) } }
fn checked(k: usize) -> usize fails Bad { if k == 2 { fail Bad.Short }; k * 2 }
fn look(s: str) -> usize { var h = 7; for b in s.bytes() { h = (h * 31 + b as usize) % 1000003 }; h }
fn looks(l: Vec<String>) -> usize { var h = 5; for s in l { h = (h * 33 + look(s)) % 1000003 }; h }
{a}fn moved(move f: move fn(usize) -> usize, n: usize) -> usize { f(n) }
{b}fn onced(f: once fn(usize) -> usize, n: usize) -> usize { f(n) }
{c}fn moved_once(move f: once fn(usize) -> usize, n: usize) -> usize { f(n) }
{d}fn often(f: fn(usize) -> usize, n: usize) -> usize { f(n) + f(n + 1) }
{e}fn rarely(f: fn(usize) -> usize, n: usize) -> usize { if n > 1000 { f(n) } else { n } }
{f}fn rarely_once(f: once fn(usize) -> usize, n: usize) -> usize { if n % 2 == 0 { f(n) } else { n } }
{g}fn rarely_moved(move f: move fn(usize) -> usize, n: usize) -> usize { if n % 2 == 0 { f(n) } else { n } }
{h}fn fails_in(f: once fn(usize) -> usize fails Bad, n: usize) -> usize fails Bad { f(n)? }
{i}fn first_none(f: fn(usize) -> usize?, n: usize) -> usize? { let a = f(n)?; Some(a + (f(n + 1) else { 3 })) }
{j}fn takes(move s: String) -> usize { look(s) }
fn packed(move a: String, move b: String) -> Vec<String> needs Alloc { [move a, move b] }
fn takes_list(move l: Vec<String>) -> usize { looks(l) }
fn takes_item(move i: Item) -> usize { look(i.name) + looks(i.all) }
fn takes_maybe(move o: String?) -> usize { if o is Some(s) { look(s) } else { 1 } }
fn takes_two(move a: String, n: usize, move b: String) -> usize { look(a) + n + look(b) }
"""
OWNED = {"S": ["made(\"{}\")", "\"{} and more\".to_string()", "String.new()"], "L": ["list(\"{}\")", "packed(made(\"{}\"), made(\"b\"))"], "I": ["item(\"{}\")"], "O": ["maybe(\"{}\")", "Some(made(\"{}\"))"]}
LOOKED = {"S": ["look({v})", "{v}.len", "look({v}.as_str())"], "L": ["looks({v})", "{v}.len", "look({v}[0])"], "I": ["look({v}.name)", "looks({v}.all)", "{v}.n"], "O": ["(if {v} is Some(q) {{ look(q) }} else {{ 1 }})"]}
TAKEN = {"S": "takes(move {v})", "L": "takes_list(move {v})", "I": "takes_item(move {v})", "O": "takes_maybe(move {v})"}
NAMED = {"S": "String", "L": "Vec<String>", "I": "Item", "O": "String?"}


class Ways:
    def __init__(self, r):
        self.r, self.n = r, 0
        self.ends = r.choice(["?", "?", "fails", "plain", "plain", "yields"])

    def name(self, of="v"):
        self.n += 1
        return f"{of}{self.n}"

    def number(self):
        return self.r.choice(["k", "k + 1", "n", "total % 7", "2", "k % 3"])

    def owned(self, kind):
        return self.r.choice(OWNED[kind]).replace("{}", self.r.choice(["a", "text {k}", "{n}", "a longer text of {k} and {n}"]))

    def looked(self, v, kind):
        return self.r.choice(LOOKED[kind]).replace("{v}", v).replace("{{", "{").replace("}}", "}")

    def taken(self, v, kind):
        return TAKEN[kind].replace("{v}", v)

    def leave(self):
        r = self.r
        if self.ends == "yields":
            return "return"
        if self.ends == "?":
            return r.choice(["return None", "return None", "return Some(total)"])
        return r.choice(["fail Bad.Short", "return total", "fail Bad.Named(made(\"why\"))"]) if self.ends == "fails" else "return total"

    def leaves(self, in_loop):
        r = self.r
        m = self.name("m")
        test = r.choice(["k == 1", "k == 2", "n % 3 == 1", "k > 5", "total % 2 == 0"])
        ways = [
            f"if {test} {{ {self.leave()} }}",
            f"let {m} = small({self.number()}) else {{ {self.leave()} }}\ntotal += {m}",
            f"let {m} = match small({self.number()}) {{ Some(q) => q, None => {{ {self.leave()} }} }}\ntotal += {m}",
            f"let {m} = checked({self.number()}) catch {{ _ => {{ {self.leave()} }} }}\ntotal += {m}",
            f"let {m} = if {test} {{ {self.leave()} }} else {{ 4 }}\ntotal += {m}",
        ]
        if self.ends == "?":
            ways += [f"let {m} = small({self.number()})?\ntotal += {m}", f"total += small({self.number()})?"] * 2
        if self.ends == "fails":
            ways += [f"let {m} = checked({self.number()})?\ntotal += {m}", f"total += checked({self.number()})?"] * 2
        if self.ends == "yields":
            ways += ["yield total", f"yield {self.number()}"] * 4
        if in_loop:
            ways += [f"if {test} {{ {r.choice(['break', 'continue'])} }}", f"let {m} = small({self.number()}) else {{ {r.choice(['break', 'continue'])} }}\ntotal += {m}"] * 3
        return r.choice(ways)

    def argument(self, in_loop=False):
        r = self.r
        if in_loop and r.random() < 0.4:
            return f"(small({self.number()}) else {{ {r.choice(['break', 'continue'])} }})"
        with_exit = {"?": [f"small({self.number()})?"], "fails": [f"checked({self.number()})?"], "plain": [], "yields": []}[self.ends]
        return r.choice([self.number(), self.number(), f"(small({self.number()}) else {{ {self.leave()} }})", *with_exit * 3])

    def closure(self, some, inside=0):
        r = self.r
        parts = []
        for v, kind in some:
            parts.append(self.taken(v, kind) if r.random() < 0.2 else self.looked(v, kind))
        body = " + ".join([*parts, "x"])
        x = r.random()
        if x < 0.15:
            body = f"{{ if x % 2 == 0 {{ return {r.choice(['x', '3'])} }}; {body} }}"
        elif x < 0.25:
            t = self.name("t")
            body = f"{{ let {t} = made(\"in {{x}}\"); {body} + look({t}) }}"
        elif x < 0.33:
            body = f"{{ if x % 3 == 0 {{ {body} }} else {{ x }} }}"
        elif x < 0.42 and not inside:
            t = self.name("g")
            body = f"{{ let {t} = {r.choice(['', 'move '])}|y: usize| {body.replace('x', 'x')} + y; {t}(x) }}"
        elif x < 0.48:
            body = f"often(|y| {body} + y, x)"
        return f"{r.choice(['move ', 'move ', ''])}|x| {body}"

    def more(self, here, d, in_loop):
        r = self.r
        v, w, q = self.name(), self.name(), self.name("q")
        leave, leaves, made = lambda: self.leave(), lambda: self.leaves(in_loop), lambda: self.owned("S")
        test = lambda: r.choice(["k == 1", "k > 1", "n % 2 == 0", "n > k"])
        here_s = [a for a, kind in here if kind == "S"]
        old = r.choice(here_s) if here_s and r.random() < 0.6 else None
        first = "" if old else f"let {v} = {made()}\n"
        a = old or v
        gone = lambda: here.remove((old, "S")) if old else None
        new = lambda name, kind: here.append((name, kind))
        x = r.randrange(32)
        if x == 0:
            new(v, "S")
            return f"var {v} = {made()}\nif {test()} {{ {v} = {made()} }}\n{leaves()}\n{v} = {made()}"
        if x == 1:
            new(v, "S")
            return f"var {v} = {made()}\n{r.choice(['onced', 'often', 'rarely', 'rarely_once'])}(|x| {{ {v} = made(\"set {{x}}\"); x }}, {self.argument()})"
        if x == 2:
            new(v, "S")
            return f"var {v} = {made()}\nlet {q} = |x: usize| {{ {v}.push_str(\"+{{x}}\"); {v}.len }}\n{leaves()}\ntotal += {q}(k) + {q}(n)"
        if x == 3:
            return f"let {v} = {self.owned('I')}\n{leaves()}\nlet {w} = move {v}.name\n{leaves()}\ntotal += look({w}) + looks({v}.all)"
        if x == 4:
            return f"let {v} = {self.owned('I')}\nlet Item {{ name, all, n: {q} }} = move {v}\n{leaves()}\ntotal += look(name) + looks(all) + {q}"
        if x == 5:
            gone()
            return f"{first}let {w} = (move {a}, {self.argument()}, {made()})\n{leaves()}\ntotal += look({w}.0) + {w}.1 + look({w}.2)"
        if x == 6:
            return f"let ({v}, {w}) = ({made()}, {self.owned('L')})\n{leaves()}\ntotal += {r.choice(['takes(move ' + v + ')', 'look(' + v + ')'])} + looks({w})"
        if x == 7:
            return f"for {v} in {self.owned('L')}.into_iter() {{\n{self.leaves(True)}\ntotal += {r.choice(['takes(move ' + v + ')', 'look(' + v + ')'])}\n}}"
        if x == 8:
            return f"for {v} in gives(\"g{{k}}\") {{\n{self.leaves(True)}\ntotal += {r.choice(['takes(move ' + v + ')', 'look(' + v + ')'])}\n}}"
        if x == 9:
            return f"var {v} = gives(\"h\")\nlet {w} = {v}.next()\n{leaves()}\nif {w} is Some({q}) {{ total += look({q}) }}\nif {v}.next() is Some({q}) {{ total += takes(move {q}) }}"
        if x == 10:
            gone()
            return f"{first}{'if ' + test() + ' { fail Bad.Named(move ' + a + ') }' if self.ends == 'fails' else 'if ' + test() + ' { total += takes(move ' + a + '); ' + leave() + ' }'}\ntotal += look({a})"
        if x == 11:
            gone()
            return f"{first}let {w} = Some(move {a})\nlet {q} = {w} else {{ {leave()} }}\n{leaves()}\ntotal += look({q})"
        if x == 12:
            return f"let {v} = maybe(\"{r.choice(['abcd', 'abc', 'ab{k}'])}\") else {{ {leave()} }}\n{leaves()}\ntotal += look({v})"
        if x == 13:
            return f"let {v} = tried(\"{r.choice(['abc', 'ab', 'a{k}{n}'])}\") catch {{ Bad.Named({q}) => {{ {r.choice([leave(), q, 'made(' + q + ')'])} }}, Bad.Short => {{ {leave()} }} }}\n{leaves()}\ntotal += look({v})"
        if x == 14:
            gone()
            return f"{first}let {w} = if {test()} {{ move {a} }} else {{ {made()} }}\n{leaves()}\ntotal += look({w})"
        if x == 15:
            gone()
            return f"{first}let {w} = match k {{ 0 => move {a}, 1 => {{ {leave()} }}, _ => {made()} }}\n{leaves()}\ntotal += look({w})"
        if x == 16:
            gone()
            return f"{first}var {w}: Vec<String> = []\n{w}.push(move {a})\n{leaves()}\n{w}.push({made()})\nlet {q} = {w}.pop() else {{ {leave()} }}\n{leaves()}\ntotal += look({q}) + looks({w})"
        if x == 17:
            return f"var {v}: Map<String, String> = Map.new()\n{v}.insert({made()}, {made()})\n{leaves()}\nlet {w} = {v}.remove(\"no\")\nif {w} is None {{ total += {v}.len }}"
        if x == 18:
            gone()
            f = r.choice(["move |x| {b}", "|x| {b}", "move |x| {{ let t = made(\"t\"); {b} + t.len }}"]).replace("{b}", f"look({a}) + x").replace("{{", "{").replace("}}", "}")
            return f"{first}let {w} = Keeps {{ f: {f.replace('|x|', '|x: usize|')} }}\n{leaves()}\ntotal += ({w}.f)(k)"
        if x == 19:
            gone()
            return f"{first}let {w} = Box.new(move {a})\n{leaves()}\ntotal += {r.choice(['look(' + w + '.contents())', 'takes(' + w + '.unbox())'])}"
        if x == 20:
            gone()
            return f"{first}let {w} = Lock.new(move {a})\n{leaves()}\n{w}.change(|mut t| {{ if {test()} {{ t = made(\"in a lock\") }} }})\n{leaves()}\ntotal += {r.choice(['takes(' + w + '.end())', w + '.read(|t| t.len)'])}"
        if x == 21:
            return f"let {v} = [{', '.join(r.choice([made(), '(maybe(' + chr(34) + 'abcd' + chr(34) + ') else { ' + leave() + ' })', 'tried(' + chr(34) + 'ab' + chr(34) + ') else { ' + leave() + ' }']) for _ in range(3))}]\ntotal += look({v}[1])"
        if x == 22:
            gone()
            return f"{first}total += [k, n, 3].iter().map(|x| if x == 2 {{ look({a}) }} else {{ x + 0 }}).sum()"
        if x == 23:
            return f"let {v}: any Named = {self.owned('I')}\n{leaves()}\ntotal += {r.choice(['look(' + v + '.name())', 'takes(' + v + '.take())'])}"
        if x == 24:
            gone()
            return f"{first}total += calls({r.choice(['', 'move '])}|| {{ let {w} = {r.choice([a + '.clone()', made()])}; if {test()} {{ return look({w}) }}; takes(move {w}) + {a}.len }})"
        if x >= 26:
            lists = [a for a, kind in here if kind == "L"]
            l = r.choice(lists) if lists and r.random() < 0.6 else None
            if l:
                here.remove((l, "L"))
            first, a = ("", l) if l else (f"var {v} = {self.owned('L')}\n", v)
            used = r.choice([
                f"let {w}: Vec<String> = {a}.into_iter().collect()", f"let {w}: Vec<String> = {a}.into_iter().filter(|q| q.len > 1).collect()", f"let {w}: Vec<String> = {a}.into_iter().map(|q| made(q)).collect()",
                f"let {w}: Vec<String> = {a}.into_iter().skip(1).collect()", f"let {w}: Vec<String> = {a}.into_iter().take(1).collect()", f"let {w}: Vec<usize> = {a}.into_iter().map(|q| q.len).collect()",
                f"var {w}: Vec<String> = []\nfor q in {a}.into_iter() {{\n{self.leaves(True)}\n{w}.push(move q)\n}}", f"var {w}: Vec<String> = [made(\"first\")]\nvar {w}b = move {a}\n{w}.append(mut {w}b)",
                f"let {w} = {a}.iter().map(|q| q.clone()).collect()", f"let {w}: Vec<String> = gives(\"c\").collect()\ntotal += looks({a})", f"let {w} = {a}.join(\"-\")", f"let {w} = Set.from_iter({a}.into_iter())",
                f"let {w}b = move {a}\nlet {w} = {w}b.clone()", f"var {w}b = {a}.into_iter()\nlet {w} = {w}b.next()\nlet {w}c: Vec<String> = {w}b.collect()\ntotal += looks({w}c)",
            ])
            kept = r.choice(["", "", f"\nlet {q} = made(\"after\")\ntotal += look({q})"])
            return f"{first}{{\nprovide Alloc = {r.choice(['Heap', 'Arena'])} {{}}\n{leaves() if r.random() < 0.5 else 'noise(1)'}\n{used}\n{leaves()}{kept}\n}}"
        return f"{{\nlet {v} = {made()}\nprovide Alloc = {r.choice(['Heap', 'Arena'])} {{}}\nlet {w} = {made()}\n{leaves()}\ntotal += {r.choice(['takes(move ' + v + ')', 'look(' + v + ')'])} + look({w})\n}}"

    def below(self, here, in_loop):
        r = self.r
        turns = r.random() < 0.7
        in_loop = in_loop or turns
        made = lambda many: [(self.name(), r.choice("SSLIO")) for _ in range(many)]
        lets = lambda some: [f"let {v} = {self.owned(kind)}" for v, kind in some]
        above, inside = made(r.choice([1, 1, 2])), made(r.choice([0, 1, 1]))
        lines = lets(above) + r.choice([["provide Alloc = Heap {}"], ["provide Alloc = Arena {}"], []]) + lets(inside)
        if r.random() < 0.3:
            lines.append(self.leaves(in_loop))
        some = r.sample(above + inside, r.randint(1, len(above + inside)))
        called = r.choice(["moved", "moved", "moved_once", "moved_once", "onced", "rarely_moved", "rarely_once", "often"])
        owned = lambda f: f if "moved" not in called or f.startswith("move ") else f"move {f}"
        y = r.random()
        if y < 0.25:
            v, kind = r.choice(above + inside)
            some = [(v, kind)]
            lines.append({"S": f"total += takes_two(move {v}, {self.argument(in_loop)}, made(\"other\"))", "L": f"let {v}p = (move {v}, {self.argument(in_loop)})\ntotal += looks({v}p.0) + {v}p.1"}.get(kind, f"let {v}p = (move {v}, {self.argument(in_loop)}, made(\"other\"))\ntotal += {v}p.1 + look({v}p.2)"))
        elif y < 0.75:
            lines.append(f"total += {called}({owned(self.closure(some))}, {self.argument(in_loop)})")
        else:
            g = self.name("f")
            lines += [f"let {g} = {owned(self.closure(some)).replace('|x|', '|x: usize|', 1)}", self.leaves(in_loop), f"total += {called}({'move ' if 'moved' in called else ''}{g}, {self.argument(in_loop)})"]
        lines += [f"total += {self.looked(*x)}" for x in above + inside if x not in some and r.random() < 0.5]
        body = "\n".join(lines)
        return f"for {self.name('i')} in 0..3usize {{\n{body}\n}}" if turns else f"{{\n{body}\n}}"

    def step(self, here, d, in_loop):
        r = self.r
        if r.random() < 0.12:
            return self.below(here, in_loop)
        if r.random() < 0.35:
            return self.more(here, d, in_loop)
        x = r.random()
        if not here or x < 0.2:
            kind = r.choice("SSSLIO")
            v = self.name()
            here.append((v, kind))
            return f"{r.choice(['let', 'let', 'var'])} {v} = {self.owned(kind)}"
        if x < 0.42:
            return self.leaves(in_loop)
        v, kind = r.choice(here)
        gone = lambda *vs: [here.remove(o) for o in vs]
        if x < 0.68:
            some = r.sample(here, min(len(here), r.choice([1, 1, 1, 2])))
            f = self.closure(some)
            called = r.choice(["moved", "moved", "onced", "moved_once", "often", "rarely", "rarely_once", "rarely_moved"])
            if r.random() < 0.7 or f.startswith("move"):
                gone(*some)
            y = r.random()
            if y < 0.55:
                return f"total += {called}({f}, {self.argument()})"
            g = self.name("f")
            f = f.replace("|x|", "|x: usize|", 1)
            between = self.leaves(in_loop) if r.random() < 0.7 else "noise(1)"
            use = r.choice([f"total += {g}({self.argument()})", f"total += {called}({r.choice(['', 'move '])}{g}, {self.argument()})", "total += 1", f"if k % 2 == 0 {{ total += {g}(k) }}", f"let {g}k = Keeps {{ f: {r.choice(['', 'move '])}{g} }}\n{between}\ntotal += ({g}k.f)(n)"])
            return f"let {g} = {f}\n{between}\n{use}"
        if x < 0.73:
            f = self.closure([(v, kind)])
            gone((v, kind))
            return r.choice([f"for q in [k, n, 3].iter().map(|x| x + 1).map({f}) {{ total += q }}", f"total += [k, n].iter().map({f}).sum()", f"total += small(k).map({f}) else {{ {self.leave()} }}", f"total += (Some(n).map({f}) else {{ 2 }})", f"for q in gives(\"g\").map(|s| s.len).map({f}) {{ {self.leaves(True)}\ntotal += q }}"])
        if x < 0.8:
            gone((v, kind))
            y = r.random()
            if y < 0.15:
                one, two = (f"{r.choice(['moved', 'rarely_moved', 'onced', 'rarely_once', 'rarely'])}({self.closure([(v, kind)])}, {self.argument()})" for _ in range(2))
                return f"if {r.choice(['k % 2 == 0', 'n > k'])} {{ total += {one} }} else {{ total += {two} }}"
            if y < 0.3:
                return f"if {r.choice(['k == 1', 'n % 2 == 0'])} {{ total += {self.taken(v, kind)} }}"
            if y < 0.5 and kind == "S":
                return f"total += takes_two(move {v}, {self.argument()}, made(\"other\"))"
            if y < 0.6 and kind == "S":
                l = self.name()
                here.append((l, "L"))
                return f"let {l}: Vec<String> = [made(\"one\"), move {v}, {r.choice(['made("two")', '(maybe("abcd") else { ' + self.leave() + ' })'])}]"
            if y < 0.7 and kind == "S":
                l = self.name()
                here.append((l, "I"))
                return f"let {l} = Item {{ name: move {v}, all: list(\"l\"), n: {self.argument()} }}"
            if y < 0.8:
                l = self.name()
                here.append((l, kind))
                return f"let {l} = move {v}"
            return f"total += {self.taken(v, kind)}"
        if x < 0.84:
            return f"total += {self.looked(v, kind)}"
        if x < 0.87 and kind in "SL":
            return f"var c{v} = {v}.clone()\n{self.leaves(in_loop)}\nc{v}.{'push_str("!")' if kind == 'S' else 'push(made("new"))'}\ntotal += c{v}.len"
        if d <= 0:
            return self.leaves(in_loop)
        inner = list(here)
        if x < 0.92:
            body = self.steps([], d - 1, True)
            return f"for {self.name('i')} in 0..{r.choice(['3usize', 'k'])} {{\n{body}\n}}"
        if x < 0.95:
            return f"{{\n{r.choice(['', 'provide Alloc = Heap {}', 'provide Alloc = Arena {}'])}\n{self.steps([], d - 1, in_loop)}\n}}"
        body = self.steps(inner, d - 1, in_loop)
        other = list(here)
        if r.random() < 0.5:
            body += f"\n}} else {{\n{self.steps(other, d - 1, in_loop)}"
        for o in list(here):
            if o not in inner or o not in other:
                here.remove(o)
        return f"if {r.choice(['k == 1', 'k > 1', 'n % 2 == 0'])} {{\n{body}\n}}"

    def steps(self, here, d, in_loop):
        return "\n".join(self.step(here, d, in_loop) for _ in range(self.r.randint(2, 6)))

    def program(self):
        r = self.r
        head = HEAD + WAYS_HEAD
        for k in "abcdefghij":
            head = head.replace(f"{{{k}}}fn", r.choice(["", "@noinline\n"]) + "fn")
        body = self.steps([], 2, False)
        gives, last, use = {"?": ("usize?", "Some(total)", "(ways(k, n) else { 77 })"), "fails": ("usize", "total", "(ways(k, n) catch { Bad.Short => 78, Bad.Named(m) => look(m) })"), "plain": ("usize", "total", "ways(k, n)"), "yields": ("Iter<usize>", "yield total", r.choice(["ways(k, n).sum()", "(ways(k, n).next() else { 5 })", "ways(k, n).take(2).sum()", "(ways(k, n).skip(1).last() else { 6 })"]))}[self.ends]
        if self.ends != "yields" and r.random() < 0.2:
            body = f"{r.choice(['return calls(|| {', 'let whole = || {', 'let whole = move || {'])}\nvar total = 0usize\n{body}\n{last}\n}}"
            last = ")" if body.startswith("return") else "whole()"
            if self.ends != "plain":
                body, last = body.replace("return calls(|| {", "let whole = || {", 1), "whole()"
            if self.ends == "fails":
                last = "whole()?"
        memory = r.choice(["provide Alloc = Heap {}"] * 5 + ["provide Alloc = Arena {}"])
        return f"{head}{r.choice(['', '@noinline' + chr(10)])}fn ways(k: usize, n: usize) -> {gives} needs Alloc{' fails Bad' if self.ends == 'fails' else ''} {{\nvar total = 0usize\n{body}\n{last}\n}}\nfn main() needs Out {{\n    {memory}\n    for k in 0..4usize {{ for n in 1..4usize {{\n        let r = {use}\n        let a = made(\"one {{k}}\"); let b = made(\"two {{n}}\"); let c = made(\"three\")\n        Out.println(\"{{r}} {{a}} {{b}} {{c}}\")\n    }} }}\n}}\n"


ALONE = [(kind, at) for kind in "SVLIPOA" for at in range(80)]


def program_of(seed, n):
    r = random.Random(f"{seed}/{n}")
    if r.random() < CHAINS:
        return Chains(r).program()
    if r.random() < WAYS:
        return Ways(r).program()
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
                return (f"refused {code[1].decode()}", None) if code else ("REFUSED WITHOUT A CODE", {"filled": first})
            ways = {"filled": first} | {mode: judge.ran(new, mode, path, since.LONGEST) for mode in MODES}
            same = len({w[:2] for w in ways.values()}) == 1
            if same and first[0] == 101 and b"given back twice" not in first[2]:
                return "stops by itself", None
            if first[0] != 0 or bytes([FILLED]) in first[1] or "\ufffd".encode() in first[1]:
                return "GIVEN BACK TWICE" if b"given back twice" in first[2] else "READS WHAT WAS GIVEN BACK", ways
            return ("right", None) if same else ("DIFFERS", ways)

        for told, again in KNOWN.items():
            known = home / "known.dream"
            known.write_text(f"@trusted\nfn main() needs Out {{\n    provide Alloc = Heap {{}}\n    let p = Alloc.alloc(24, 8)\n    p.store(65)\n    Alloc.free(p, 24, 8)\n    {again}\n}}\n")
            done = subprocess.run([filling, "run", "--release", "--no-cache", "--accept-assume", str(known)], env={**os.environ, "DREAM_WAITS_FOR_STD": "1"}, capture_output=True, text=True)
            if told not in done.stdout + done.stderr:
                sys.exit(f"a compiler that fills says nothing of {told} for\n{known.read_text()}{done.stdout}{done.stderr}")

        def work(k):
            n = k
            while time.time() < ends and n < PROGRAMS:
                path = home / f"p{k}.dream"
                text = program_of(seed, n)
                if WITHOUT and re.search(WITHOUT, text[text.index("var total = 0usize" if "var total = 0usize" in text else "    k\n}\n"):]):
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
