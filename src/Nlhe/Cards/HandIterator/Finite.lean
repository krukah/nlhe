import Nlhe.Cards.HandIterator

namespace Nlhe

namespace HandIterator

open Bits

open Gosper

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

end HandIterator
end Nlhe
