import Nlhe.Translate.Lattice

namespace Nlhe

namespace Lattice

variable
  {P : Type}
  (l : Lattice P)

/-- The anchor nearest `x`, the first of any tie: the engine's `snap`. -/
def
  snap
    (x : ℚ)
  :
    l.Anchor
  :=
    ((List.finRange l.pairs.length).argmin fun a => |l.scalar a - x|).getD l.first

theorem
  snap_mem
    (x : ℚ)
  :
    (List.finRange l.pairs.length).argmin (fun a => |l.scalar a - x|) = some (l.snap x)
  :=
    by
    cases h : (List.finRange l.pairs.length).argmin fun a => |l.scalar a - x| with
    | none => exact absurd (List.argmin_eq_none.mp h) (List.ne_nil_of_length_pos (by simpa using l.length_pos))
    | some a => simp [snap, h]

/-- No anchor is nearer `x` than its snap. -/
theorem
  abs_snap_le
    (x : ℚ)
    (a : l.Anchor)
  :
    |l.scalar (l.snap x) - x| ≤ |l.scalar a - x|
  :=
    List.le_of_mem_argmin (f := fun a => |l.scalar a - x|) (List.mem_finRange a) (l.snap_mem x)

end Lattice
end Nlhe
