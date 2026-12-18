import Nlhe.Translate.Lattice

namespace Nlhe

/-- The engine's `EXACT_SNAP_TOLERANCE`: an observation within 5% of an anchor sits on it. -/
def
  exactSnapTolerance
  :
    ℚ
  :=
    1 / 20

namespace Lattice

variable
  {P : Type}
  (l : Lattice P)

/-- The first anchor within the relative tolerance of `x`: the engine's `exact`. -/
def
  exact
    (x : ℚ)
  :
    Option l.Anchor
  :=
    (List.finRange l.pairs.length).find? fun a => |l.scalar a - x| ≤ exactSnapTolerance * max |l.scalar a| 1

theorem
  abs_exact_le
    {x : ℚ}
    {a : l.Anchor}
    (h : l.exact x = some a)
  :
    |l.scalar a - x| ≤ exactSnapTolerance * max |l.scalar a| 1
  :=
    by
    simpa using List.find?_some h

end Lattice
end Nlhe
