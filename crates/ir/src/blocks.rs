use crate::*;

impl BlockOp {
    pub fn of(op: &Inst) -> Option<(BlockOp, [Value; 3])> {
        Some(match *op {
            Inst::MemCopy(x, y, n, _) => (BlockOp::Copy, [x, y, n]),
            Inst::MemMove(x, y, n, _) => (BlockOp::Move, [x, y, n]),
            Inst::MemSet(x, y, n, _) => (BlockOp::Fill, [x, y, n]),
            Inst::MemEq(x, y, n) => (BlockOp::Same, [x, y, n]),
            Inst::MemCmp(x, y, n) => (BlockOp::Order, [x, y, n]),
            _ => return None,
        })
    }
    fn inst(self, [x, y, n]: [Value; 3]) -> Inst {
        match self {
            BlockOp::Copy => Inst::MemCopy(x, y, n, 0),
            BlockOp::Move => Inst::MemMove(x, y, n, 0),
            BlockOp::Fill => Inst::MemSet(x, y, n, 0),
            BlockOp::Same => Inst::MemEq(x, y, n),
            BlockOp::Order => Inst::MemCmp(x, y, n),
        }
    }
    pub fn sig(self) -> Sig {
        let second = if self == BlockOp::Fill { Type::I8 } else { Type::PTR };
        let rets = match self {
            BlockOp::Same => vec![Type::B1],
            BlockOp::Order => vec![Type::I32],
            _ => vec![],
        };
        Sig { params: [Type::PTR, second, Type::I64].map(Param::new).to_vec(), rets, errs: None, conv: Conv::Dream }
    }
    pub fn attrs(self) -> FuncAttrs {
        FuncAttrs { inline: Inline::Never, block: Some(self), ..FuncAttrs::default() }
    }
    pub fn function(self) -> Function {
        let mut f = Function { sig: self.sig(), attrs: self.attrs(), ..Function::default() };
        let mut b = Builder::start(&mut f);
        let i = b.emit(self.inst([0, 1, 2].map(|k| b.param(k))));
        let results: Vec<Value> = b.f.insts[i].results().collect();
        b.ret(&results);
        f
    }
}

pub fn share_all(m: &mut Module) {
    if m.narrow {
        return;
    }
    for op in BlockOp::ALL {
        let id = m.declare(format!("bytes.{op}"), op.sig(), op.attrs());
        m.define(id, op.function());
    }
}
