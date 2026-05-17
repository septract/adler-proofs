import Memcmp.Funs

namespace Memcmp

open Aeneas Aeneas.Std Result

/-- Smoke test: two empty slices compare equal (return 0). -/
theorem compare_bytes_empty_empty :
    compare_bytes (Slice.new Std.U8) (Slice.new Std.U8) = ok 0#i8 := by
  unfold compare_bytes
  simp [Slice.new, Slice.len]
  unfold compare_bytes_loop
  simp [Slice.len]

#print axioms compare_bytes_empty_empty

end Memcmp
