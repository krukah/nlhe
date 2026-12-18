import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Style

namespace Nlhe

/-- The engine's `Lattice<A, P>`: anchors on one scalar axis, strictly ascending and at least
one, each carrying a payload. Scalars are rationals where the engine has finite floats: bet
ratios are rational, and nothing here rounds. -/
structure
  Lattice
    (P : Type)
  where
    pairs     : List (ℚ × P)
    nonempty  : pairs ≠ []
    ascending : (pairs.map Prod.fst).Pairwise (· < ·)

/-- The engine's `Anchor`: an index into a lattice. -/
abbrev
  Lattice.Anchor
    {P : Type}
    (l : Lattice P)
  :
    Type
  :=
    Fin l.pairs.length

namespace Lattice

variable
  {P : Type}
  (l : Lattice P)

/-- The engine's `FromIterator`: sorts the pairs by scalar; none when empty or a scalar
repeats, where the engine panics. -/
def
  ofList?
    (pairs : List (ℚ × P))
  :
    Option (Lattice P)
  :=
    let sorted := pairs.mergeSort fun a b => a.1 ≤ b.1
    if h : sorted ≠ [] ∧ (sorted.map Prod.fst).Pairwise (· < ·) then some ⟨sorted, h.1, h.2⟩ else none

instance
  [Inhabited P]
  :
    Inhabited (Lattice P)
  :=
    ⟨⟨[(0, default)], by simp, by simp⟩⟩

theorem
  length_pos
  :
    0 < l.pairs.length
  :=
    List.length_pos_iff.mpr l.nonempty

/-- Anchor count, at least one. -/
def
  len
  :
    Nat
  :=
    l.pairs.length

def
  scalars
  :
    List ℚ
  :=
    l.pairs.map Prod.fst

def
  scalar
    (a : l.Anchor)
  :
    ℚ
  :=
    l.pairs[a].1

def
  payload
    (a : l.Anchor)
  :
    P
  :=
    l.pairs[a].2

def
  first
  :
    l.Anchor
  :=
    ⟨0, l.length_pos⟩

def
  last
  :
    l.Anchor
  :=
    ⟨l.pairs.length - 1, Nat.sub_lt l.length_pos Nat.one_pos⟩

theorem
  scalar_lt_scalar
    {a   : l.Anchor}
    {b   : l.Anchor}
    (lt  : a < b)
  :
    l.scalar a < l.scalar b
  :=
    by
    have := List.pairwise_iff_getElem.mp l.ascending a b (by simp) (by simp) lt
    simpa [scalar] using this

end Lattice
end Nlhe
