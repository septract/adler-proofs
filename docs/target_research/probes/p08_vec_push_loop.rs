// Probe: building output via Vec::push in a loop.

pub fn duplicate(s: &[u8]) -> Vec<u8> {
    let mut out: Vec<u8> = Vec::new();
    let mut i = 0;
    while i < s.len() {
        out.push(s[i]);
        out.push(s[i]);
        i += 1;
    }
    out
}
