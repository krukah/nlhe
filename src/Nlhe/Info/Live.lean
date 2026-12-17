import Mathlib.Data.Fintype.Card
import Mathlib.Data.Finset.Card
import Style

namespace Nlhe

/-- The engine's `Live`: which positions, counted from the dealer, are still in, one bit each in
a `u16`. The model is the set of those positions, all below sixteen. -/
structure
  Live
  where
    private ofMask ::
    private mask : UInt16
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

/-- The positions in, as a set. -/
def
  toFinset
    (l : Live)
  :
    Finset Nat
  :=
    l.seats.toFinset

theorem
  mem_toFinset
    {l : Live}
    {p : Nat}
  :
    p ∈ l.toFinset ↔ l.contains p = true
  :=
    by
    rw [toFinset, List.mem_toFinset, mem_seats]

theorem
  toFinset_injective
  :
    Function.Injective toFinset
  :=
    by
    intro ⟨a⟩ ⟨b⟩ same
    simp only [ofMask.injEq]
    apply UInt16.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro p
    have := congrArg (p ∈ ·) same
    simp only [mem_toFinset, contains, eq_iff_iff] at this
    exact Bool.eq_iff_iff.mpr this

@[ext]
theorem
  ext
    {a    : Live}
    {b    : Live}
    (same : ∀ p, a.contains p = b.contains p)
  :
    a = b
  :=
    toFinset_injective (Finset.ext fun p => by rw [mem_toFinset, mem_toFinset, same])

/-- The engine's `FromIterator<Position>`: positions sixteen and past do not fit and are left
out. -/
def
  ofList
    (positions : List Nat)
  :
    Live
  :=
    ⟨positions.foldl (fun mask p => if p < 16 then mask ||| (1 <<< p.toUInt16) else mask) 0⟩

private theorem
  testBit_foldl
    (positions : List Nat)
    (start     : UInt16)
    (q         : Nat)
  :
    (positions.foldl (fun mask p => if p < 16 then mask ||| (1 <<< p.toUInt16) else mask) start).toNat.testBit q
      = (start.toNat.testBit q || decide (q < 16 ∧ q ∈ positions))
  :=
    by
    induction positions generalizing start with
    | nil => simp
    | cons p rest ih =>
      rw [List.foldl_cons, ih]
      split
      · rename_i small
        have shift : ((1 : UInt16) <<< p.toUInt16).toNat = 2 ^ p := by
          have table : ∀ q : Fin 16, ((1 : UInt16) <<< q.val.toUInt16).toNat = 2 ^ q.val := by decide
          exact table ⟨p, small⟩
        rw [UInt16.toNat_or, Nat.testBit_or, shift, Nat.testBit_two_pow]
        by_cases same : q = p
        · subst same
          simp [small]
        · simp [Ne.symm same, same]
      · rename_i big
        by_cases same : q = p
        · subst same
          simp [big]
        · simp [same]

theorem
  contains_ofList
    (positions : List Nat)
    (p         : Nat)
  :
    (ofList positions).contains p = decide (p < 16 ∧ p ∈ positions)
  :=
    by
    simp [contains, ofList, testBit_foldl]

theorem
  toFinset_ofList
    (positions : List Nat)
  :
    (ofList positions).toFinset = (Finset.range 16).filter (· ∈ positions)
  :=
    by
    ext p
    rw [mem_toFinset, contains_ofList, Finset.mem_filter, Finset.mem_range]
    simp

/-- How many are in: the engine's `count()`. -/
def
  count
    (l : Live)
  :
    Nat
  :=
    l.seats.length

theorem
  count_eq_card
    (l : Live)
  :
    l.count = l.toFinset.card
  :=
    (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm

/-- The `u16`: the engine's `u16::from(live)`. -/
def
  toUInt16
    (l : Live)
  :
    UInt16
  :=
    l.mask

/-- The engine's `Live::from(u16)`. -/
def
  ofUInt16
    (mask : UInt16)
  :
    Live
  :=
    ⟨mask⟩

theorem
  ofUInt16_toUInt16
    (l : Live)
  :
    ofUInt16 l.toUInt16 = l
  :=
    rfl

theorem
  toUInt16_ofUInt16
    (mask : UInt16)
  :
    (ofUInt16 mask).toUInt16 = mask
  :=
    rfl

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
