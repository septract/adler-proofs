// Probe: recursive function on owned Vec, accumulator-style.

pub fn sum_vec(v: Vec<u32>) -> u64 {
    let mut acc: u64 = 0;
    for x in v {
        acc = acc.wrapping_add(x as u64);
    }
    acc
}
