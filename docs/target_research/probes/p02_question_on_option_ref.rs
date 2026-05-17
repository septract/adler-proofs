// Probe: `?` on Option<&_> inside a constructor.
// Hickory's BinDecoder::peek had this shape and Aeneas said "Unimplemented".

pub struct Wrap(pub u8);

pub fn peek(buf: &[u8]) -> Option<Wrap> {
    Some(Wrap(*buf.first()?))
}
