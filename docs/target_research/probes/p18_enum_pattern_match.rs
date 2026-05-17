// Probe: nontrivial enum + match on it.

pub enum Op {
    Add(u32),
    Sub(u32),
    Mul(u32),
    Reset,
}

pub fn apply(state: u32, op: &Op) -> u32 {
    match op {
        Op::Add(n) => state.wrapping_add(*n),
        Op::Sub(n) => state.wrapping_sub(*n),
        Op::Mul(n) => state.wrapping_mul(*n),
        Op::Reset => 0,
    }
}

pub fn apply_seq(initial: u32, ops: &[Op]) -> u32 {
    let mut state = initial;
    for op in ops {
        state = apply(state, op);
    }
    state
}
