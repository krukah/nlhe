import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.List.MinMax
import Mathlib.Data.List.Sort
import Mathlib.Tactic.Linarith
import Style

namespace Nlhe

/-- The engine's `EXACT_SNAP_TOLERANCE`: an observation within 5% of an anchor sits on it. -/
def
  exactSnapTolerance
  :
    ℚ
  :=
    1 / 20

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

/-- The engine's `Bracket`: the anchors either side of an observation, equal when it clamps at
an end. -/
structure
  Lattice.Bracket
    {P : Type}
    (l : Lattice P)
  where
    lo : l.Anchor
    hi : l.Anchor
  deriving DecidableEq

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

def
  Bracket.IsClamped
    {l : Lattice P}
    (b : l.Bracket)
  :
    Prop
  :=
    b.lo = b.hi

instance
  {l : Lattice P}
  (b : l.Bracket)
  :
    Decidable b.IsClamped
  :=
    inferInstanceAs (Decidable (_ = _))

/-- The anchors either side of `x`: the engine's `bracket`. Below the first anchor or above the
last it clamps there; otherwise `hi` is the first anchor at or past `x`. -/
def
  bracket
    (x : ℚ)
  :
    l.Bracket
  :=
    if x ≤ l.scalar l.first then ⟨l.first, l.first⟩
    else if l.scalar l.last ≤ x then ⟨l.last, l.last⟩
    else
      let hi := ((List.finRange l.pairs.length).find? (x ≤ l.scalar ·)).getD l.last
      ⟨⟨hi.val - 1, by omega⟩, hi⟩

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

/-- The pseudo-harmonic chance of the lower anchor [Ganzfried & Sandholm 2013]:
`(B - x)(1 + A) / ((B - A)(1 + x))` for `x` between anchors `A` and `B`. -/
def
  pharmonic
    (b : l.Bracket)
    (x : ℚ)
  :
    ℚ
  :=
    let lo := l.scalar b.lo
    let hi := l.scalar b.hi
    (hi - x) * (1 + lo) / ((hi - lo) * (1 + x))

/-- Between two nonnegative anchors the lower one's pseudo-harmonic chance is a probability. -/
theorem
  pharmonic_mem_Icc
    {b        : l.Bracket}
    {x        : ℚ}
    (nonneg   : 0 ≤ l.scalar b.lo)
    (above    : l.scalar b.lo ≤ x)
    (below    : x ≤ l.scalar b.hi)
    (distinct : l.scalar b.lo < l.scalar b.hi)
  :
    l.pharmonic b x ∈ Set.Icc 0 1
  :=
    by
    simp only [pharmonic]
    have den : 0 < (l.scalar b.hi - l.scalar b.lo) * (1 + x) := by nlinarith
    refine ⟨div_nonneg (by nlinarith) den.le, (div_le_one₀ den).mpr (by nlinarith)⟩

/-- The engine's `harmonic`, given the uniform draw `u ∈ [0, 1)` its generator would make. -/
def
  harmonic
    (x : ℚ)
    (u : ℚ)
  :
    l.Anchor
  :=
    let b := l.bracket x
    if b.IsClamped ∨ u < l.pharmonic b x then b.lo else b.hi

/-- The more likely side of `harmonic`, for replay: the engine's `phargmax`. -/
def
  phargmax
    (x : ℚ)
  :
    l.Anchor
  :=
    let b := l.bracket x
    if b.IsClamped ∨ 1 / 2 ≤ l.pharmonic b x then b.lo else b.hi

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
