import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Style

namespace Nlhe

/-- The engine's `Live`: which positions, counted from the dealer, are still in, one bit each in
a `u16`. The model is the set of those positions, all below sixteen. -/
structure
  Live
  where
    ofMask ::
    mask : UInt16
  deriving DecidableEq

namespace Live

/-- Whether a position is in: the engine's `contains`. -/
def
  contains
    (l : Live)
    (p : Nat)
  :
    Bool
  :=
    l.mask.toNat.testBit p

theorem
  contains_lt
    {l    : Live}
    {p    : Nat}
    (held : l.contains p = true)
  :
    p < 16
  :=
    by
    by_contra far
    have := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le l.mask.toNat_lt (Nat.pow_le_pow_right (by omega)
      (Nat.le_of_not_lt far)))
    simp_all [contains]

/-- Positions in, ascending: the engine's `seats()`. -/
def
  seats
    (l : Live)
  :
    List Nat
  :=
    (List.range 16).filter l.contains

theorem
  mem_seats
    {l : Live}
    {p : Nat}
  :
    p ∈ l.seats ↔ l.contains p = true
  :=
    by
    simp only [seats, List.mem_filter, List.mem_range, and_iff_right_iff_imp]
    exact contains_lt

/-- How many are in: the engine's `count()`. -/
def
  count
    (l : Live)
  :
    Nat
  :=
    l.seats.length

instance
  :
    Inhabited Live
  :=
    ⟨⟨0⟩⟩

instance
  :
    Repr Live
  :=
    ⟨fun l _ => repr l.seats⟩

end Live
end Nlhe
