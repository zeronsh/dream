use super::*;
use c::{Given, INTRINSICS, at_home};
use dream_asm::{Arch, File, Operand, Reg, Template, Touches, register};
use dream_base::written::token_text;

struct Result_ {
    name: Name,
    ty: TyId,
    reg: Option<Reg>,
}

impl Parser<'_> {
    pub(crate) fn at_asm(&self, i: usize) -> bool {
        let t = self.token_at(i);
        t.kind == Ident && t.val == sym::ASM.0 && self.token_at(i + 1).kind == Ident && self.token_at(i + 2).kind == KwFn
    }
    fn register(&mut self, arch: Arch) -> R<Reg> {
        let name = self.ident()?;
        match register(arch, base_name(name.sym)) {
            Some(r) => Ok(r),
            None => self.err("E0908", name.span, format!("`{}` is not a register of {}", name.sym, arch.name())),
        }
    }
    fn bound(&mut self, arch: Arch) -> R<Option<Reg>> {
        if self.eat(KwIn) { self.register(arch).map(Some) } else { Ok(None) }
    }
    pub(crate) fn asm_fn(&mut self) -> R<(Name, ItemKind)> {
        self.bump();
        let arch = self.ident()?;
        let Some(arch) = Arch::from_name(base_name(arch.sym)) else {
            return self.err("E0908", arch.span, "assembly is written for one kind of processor: `asm x64 fn`, `asm arm64 fn` or `asm riscv64 fn`");
        };
        self.expect(KwFn)?;
        let name = self.ident()?;
        let mut generics = self.generics()?;
        let from = self.params.len();
        let (mut operands, mut given, mut results): (Vec<Operand>, Vec<(Name, Given)>, Vec<Result_>) = (vec![], vec![], vec![]);
        self.delimited(LParen, false, |p| {
            let mode = p.mode();
            let name = p.ident()?;
            p.expect(Colon)?;
            let mut ty = p.ty()?;
            let reg = p.bound(arch)?;
            let how = match (mode, p.ast.tys[ty].kind) {
                (_, TyKind::Slice(_)) => Given::Slice,
                (Mode::Mut, _) => Given::Changed,
                (_, TyKind::View(inner)) => {
                    if !p.as_written {
                        ty = inner;
                    }
                    Given::Address
                }
                (_, TyKind::Path(path)) if p.ast.single_ident(path).is_some_and(|n| says(n.sym, sym::STR)) => Given::Text,
                _ => Given::Value,
            };
            given.push((name, how));
            operands.push(Operand { name: name.sym.as_str().into(), file: File::General, bytes: 0, reg, input: true, output: None });
            Ok(Some(Param { name, mode, ty, from: List::EMPTY, default: ExprId::NONE }))
        }, |p, x| p.params.extend(x))?;
        let params = self.ast.params.commit(&mut self.params, from);
        if self.eat(Arrow) {
            if self.at(LParen) && self.nth(1).kind == Ident && self.nth(2).kind == Colon {
                self.delimited(LParen, false, |p| {
                    let name = p.ident()?;
                    p.expect(Colon)?;
                    let ty = p.ty()?;
                    let reg = p.bound(arch)?;
                    Ok(Some(Result_ { name, ty, reg }))
                }, |_, x| results.extend(x))?;
            } else {
                let span = self.span();
                let ty = self.ty()?;
                let reg = self.bound(arch)?;
                results.push(Result_ { name: Name { sym: sym::RESULT, span }, ty, reg });
            }
        }
        for (k, r) in results.iter().enumerate() {
            let own = r.name.sym.as_str();
            match operands.iter().position(|o| o.name == own) {
                Some(i) if operands[i].output.is_some() => return self.err("E0908", r.name.span, format!("`{own}` is returned twice")),
                Some(i) => {
                    if !matches!(given.get(i), Some((_, Given::Value))) {
                        return self.err("E0908", r.name.span, format!("`{own}` is given as an address, so it cannot be returned as a value"));
                    }
                    if operands[i].reg.is_some() && r.reg.is_some() && operands[i].reg != r.reg {
                        return self.err("E0908", r.name.span, format!("`{own}` comes in one register and leaves in another: give the result a name of its own"));
                    }
                    operands[i].reg = operands[i].reg.or(r.reg);
                    operands[i].output = Some(k as u8);
                }
                None => operands.push(Operand { name: own.into(), file: File::General, bytes: 0, reg: r.reg, input: false, output: Some(k as u8) }),
            }
        }
        let (mut touches, mut stack, mut changes, mut spent) = (Touches::Everything, 0, vec![], 0);
        let (mut requires, mut ensures) = (vec![], vec![]);
        loop {
            match self.peek() {
                KwRequires => {
                    self.bump();
                    requires.push(self.in_head(|p| p.expr())?);
                }
                KwEnsures => {
                    self.bump();
                    ensures.push(self.in_head(|p| p.expr())?);
                }
                KwWhere => self.wheres(&mut generics)?,
                Ident if says(self.cur.sym(), sym::PURE) => {
                    self.bump();
                    touches = Touches::Nothing;
                }
                Ident if says(self.cur.sym(), sym::READS) => {
                    self.bump();
                    touches = Touches::Reads;
                }
                Ident if says(self.cur.sym(), sym::CHANGES) => {
                    self.bump();
                    loop {
                        let used_up = results.len() + spent;
                        if self.peek() == Ident
                            && let Some(o) = operands.iter_mut().find(|o| o.name == self.cur.sym().as_str())
                        {
                            let name = self.ident()?;
                            if o.output.is_some() {
                                return self.err("E0908", name.span, format!("`{}` is returned, so it is known to change", name.sym));
                            }
                            o.output = Some(used_up as u8);
                            spent += 1;
                            if !self.eat(Comma) {
                                break;
                            }
                            continue;
                        }
                        let r = self.register(arch)?;
                        if !changes.contains(&r) {
                            changes.push(r);
                        }
                        if !self.eat(Comma) {
                            break;
                        }
                    }
                }
                Ident if says(self.cur.sym(), sym::STACK) => {
                    self.bump();
                    let s = self.span();
                    let t = self.bump();
                    match token_text(&t).replace('_', "").parse::<u32>() {
                        Ok(n) if t.kind == Int && n > 0 && n <= 1 << 16 => stack = n,
                        _ => return self.err("E0908", s, "`stack` takes the number of bytes below the stack pointer that are used at most, up to 65536"),
                    }
                }
                _ => break,
            }
        }
        if !self.at(LBrace) {
            return self.unexpected("`pure`, `reads`, `changes`, `stack`, `requires`, `ensures` or the instructions in `{ }`");
        }
        let open = self.i;
        let close = self.token_at(open).close_index().min(self.end);
        let toks: Vec<Token> = (open + 1..close).map(|i| self.token_at(i)).collect();
        let span = self.span().to(self.token_at(close).span());
        self.seek(close);
        self.expect(RBrace)?;
        let body_tokens = TokenRange { start: open as u32, end: self.i as u32 };
        let ret = match &results[..] {
            [] => TyId::NONE,
            [one] => one.ty,
            _ => {
                let tys = self.ast.ty_lists.extend(results.iter().map(|r| r.ty).collect::<Vec<_>>());
                self.ast.tys.push(Ty { kind: TyKind::Tuple(tys), span: name.span })
            }
        };
        let requires = self.ast.expr_lists.extend(requires);
        let ensures = self.ast.expr_lists.extend(ensures);
        let mut decl = FnDecl { flavor: FnFlavor::Normal, generics, params, ret, from: List::EMPTY, needs: List::EMPTY, fails: List::EMPTY, fails_from: List::EMPTY, requires, ensures, body: ExprId::NONE, body_tokens: TokenRange::default() };
        if self.as_written {
            decl.body_tokens = body_tokens;
            return Ok((name, ItemKind::Fn(decl)));
        }
        let consts: Vec<Name> = self.ast.generic_params[generics.params].iter().filter(|g| g.const_ty.is_some()).map(|g| g.name).collect();
        let first = toks.first().map_or(span, |t| t.span());
        let in_place = toks.iter().all(|t| !t.is_made()) && toks.windows(2).all(|t| t[0].hi <= t[1].lo);
        let mut text = String::new();
        let mut depth = 0i32;
        for t in &toks {
            let is_line = t.nl && depth == 0 && !text.is_empty();
            depth += t.kind.is_open() as i32 - matches!(t.kind, RParen | RBracket | RBrace) as i32;
            let to = (t.lo - first.lo.min(t.lo)) as usize;
            let gap = if in_place { to.saturating_sub(text.len()) } else { (t.ws || t.nl) as usize };
            let gap = if t.nl && !text.is_empty() { gap.max(1) } else { gap };
            text.extend(std::iter::repeat_n(' ', gap));
            if is_line {
                text.pop();
                text.push('\n');
            }
            text += token_text(t);
        }
        let template = Template { arch, touches, stack, operands, changes, consts: consts.iter().map(|n| (n.sym.as_str().to_string(), 0)).collect(), text };
        let s = name.span;
        let args = self.handed(&given);
        let args = self.ast.expr_lists.extend(args);
        let args = self.made(ExprKind::Tuple(args), s);
        let consts: Vec<ExprId> = consts.iter().map(|n| self.made_name(n.sym, s)).collect();
        let consts = self.ast.expr_lists.extend(consts);
        let consts = self.made(ExprKind::Tuple(consts), s);
        let text = self.made(ExprKind::Str(Symbol::intern(&template.name())), if in_place { Span::new(first.lo, span.hi) } else { span });
        let intrinsic = if touches == Touches::Nothing { "machine_pure" } else { "machine" };
        let call = self.made_call(at_home(intrinsic, INTRINSICS), &[(Mode::Read, text), (Mode::Read, args), (Mode::Read, consts)], s);
        decl.body = self.made_block(vec![], call, s);
        Ok((name, ItemKind::Fn(decl)))
    }
}
