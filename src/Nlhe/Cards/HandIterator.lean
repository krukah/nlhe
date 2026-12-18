import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Cards
import Nlhe.Cards.Hand.AtLeast
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Of
import Nlhe.Cards.Hand.Size
import Nlhe.Cards.Hand.Ops
import Nlhe.Cards.Hand.Finset
import Nlhe.Cards.Gosper
import Nlhe.Cards.Gosper.Next
import Nlhe.Cards.Gosper.Step

namespace Nlhe

/-- Every hand of `n` cards that avoids a mask, in increasing order of their words, laid out as in
the engine: the next word to yield and the mask. The next word comes from Gosper's hack, the
least larger word with as many bits set. -/
structure
  HandIterator
  where
    next : UInt64
    mask : UInt64

namespace HandIterator

open Bits
open Gosper

/-- Gosper's hack: the least word above `x` with the same number of bits set. The engine computes
the same word with a shift by `trailing_zeros`; this form divides by the lowest set bit. -/
def
  permute
    (x : UInt64)
  :
    UInt64
  :=
    let low := x &&& (0 - x)
    let ripple := x + low
    (((ripple ^^^ x) >>> 2) / low) ||| ripple

theorem
  permute_toNat
    (x     : UInt64)
    (pos   : x.toNat ≠ 0)
    (small : x.toNat < 2 ^ 52)
  :
    (permute x).toNat = step x.toNat
  :=
    by
    have neg : (0 - x).toNat = 2 ^ 64 - x.toNat := by
      rw [UInt64.toNat_sub]
      simp only [UInt64.toNat_zero, Nat.add_zero]
      exact Nat.mod_eq_of_lt (by omega)
    have low : (x &&& (0 - x)).toNat ≤ x.toNat := by
      rw [UInt64.toNat_and]
      exact Nat.and_le_left
    simp only [
      permute,
      step,
      UInt64.toNat_or,
      UInt64.toNat_div,
      UInt64.toNat_shiftRight,
      UInt64.toNat_xor,
      UInt64.toNat_add
    ]
    rw [
      Nat.mod_eq_of_lt (by omega),
      UInt64.toNat_and,
      neg,
      show UInt64.toNat 2 % 64 = 2 from rfl,
      Nat.shiftRight_eq_div_pow
    ]

/-- Nothing left: no bits, or a bit past the deck. -/
def
  exhausted
    (x : UInt64)
  :
    Bool
  :=
    x == 0 || x >>> 52 != 0

/-- From `x` on, the first word that avoids the mask, or zero once the words run out. -/
def
  skip
    (mask : UInt64)
    (x    : UInt64)
  :
    UInt64
  :=
    if exhausted x || x &&& mask == 0 then x
    else if _ : x < permute x then skip mask (permute x)
    else 0
termination_by 2 ^ 64 - x.toNat
decreasing_by
  have := (permute x).toNat_lt
  have : x.toNat < (permute x).toNat := ‹x < permute x›
  omega

private theorem
  skip_ge
    (mask : UInt64)
    (x    : UInt64)
  :
    skip mask x = 0 ∨ x.toNat ≤ (skip mask x).toNat
  :=
    by
    induction x using skip.induct mask with
    | case1 x stop =>
      rw [skip]
      simp only [stop, ↓reduceIte]
      exact Or.inr (Nat.le_refl _)
    | case2 x go grows ih =>
      rw [skip]
      simp only [go, grows, ↓reduceDIte]
      exact ih.imp_right fun le => Nat.le_trans (Nat.le_of_lt grows) le
    | case3 x go grows =>
      rw [skip]
      simp only [go, grows, ↓reduceDIte]
      exact Or.inl rfl

/-- The word after `x`, or zero once the words run out. -/
def
  succ
    (mask : UInt64)
    (x    : UInt64)
  :
    UInt64
  :=
    if x < permute x then skip mask (permute x) else 0

private theorem
  succ_gt
    (mask : UInt64)
    (x    : UInt64)
  :
    succ mask x = 0 ∨ x.toNat < (succ mask x).toNat
  :=
    by
    unfold succ
    split
    · next grows => exact (skip_ge mask _).imp_right fun le => Nat.lt_of_lt_of_le grows le
    · exact Or.inl rfl

/-- The `n`-card hands that avoid `mask`: the engine's `HandIterator::from((n, mask))`. -/
def
  «of»
    (n    : Nat)
    (mask : Hand)
  :
    HandIterator
  :=
    ⟨skip mask.toBits ((1 <<< n.toUInt64) - 1), mask.toBits⟩

/-- How many hands remain to be yielded from the start: the engine's `combinations()`, `C(52 - |mask|, n)`. -/
def
  combinations
    (n    : Nat)
    (mask : Hand)
  :
    Nat
  :=
    (52 - mask.size).choose n

instance
  :
    Std.Iterator HandIterator Id Hand
  where
    IsPlausibleStep it
      | .yield it' h => exhausted it.internalState.next = false ∧ h = Hand.ofBits it.internalState.next ∧
          it'.internalState = ⟨succ it.internalState.mask it.internalState.next, it.internalState.mask⟩
      | .skip _ => False
      | .done => exhausted it.internalState.next = true
    step it := pure (if done : exhausted it.internalState.next then .deflate ⟨.done, done⟩
      else .deflate ⟨.yield ⟨⟨succ it.internalState.mask it.internalState.next, it.internalState.mask⟩⟩
          (Hand.ofBits it.internalState.next), Bool.eq_false_iff.mpr done, rfl, rfl⟩)

/-- Steps left: zero when exhausted, else the room above the next word. -/
private def
  room
    (it : HandIterator)
  :
    Nat
  :=
    if exhausted it.next then 0 else 2 ^ 64 - it.next.toNat

private theorem
  room_succ
    (mask   : UInt64)
    (x      : UInt64)
    (live   : exhausted x = false)
  :
    room ⟨succ mask x, mask⟩ < room ⟨x, mask⟩
  :=
    by
    have lt := x.toNat_lt
    have : room ⟨x, mask⟩ = 2 ^ 64 - x.toNat := by simp [room, live]
    rw [this]
    simp only [room]
    rcases succ_gt mask x with zero | gt
    · rw [zero]
      simp only [exhausted]
      simp
      omega
    · have := (succ mask x).toNat_lt
      split <;> omega

private def
  finitenessRelation
  :
    Std.Iterators.FinitenessRelation HandIterator Id
  where
    Rel := InvImage (· < ·) fun it => room it.internalState
    wf  := InvImage.wf _ Nat.lt_wfRel.wf
    subrelation {it' it} plausible := by
      obtain ⟨step, succ, plausible⟩ := plausible
      cases step with
      | yield after h =>
        cases succ
        obtain ⟨live, _, rest⟩ := plausible
        simp only [InvImage]
        rw [rest]
        exact room_succ _ _ live
      | skip _ => exact plausible.elim
      | done => cases succ

instance
  :
    Std.Iterators.Finite HandIterator Id
  :=
    .of_finitenessRelation finitenessRelation

instance
  {n : Type → Type}
  [Monad n]
  :
    Std.IteratorLoop HandIterator Id n
  :=
    .defaultImplementation

instance
  :
    Std.LawfulIteratorLoop HandIterator Id Id
  :=
    Std.instLawfulIteratorLoopDefaultImplementation _ _ _

/-- Iterates the hands. -/
def
  iter
    (it : HandIterator)
  :
    Std.Iter (α := HandIterator) Hand
  :=
    ⟨it⟩

/-- The hands, in order. -/
def
  toList
    (it : HandIterator)
  :
    List Hand
  :=
    it.iter.toList

end HandIterator
end Nlhe
