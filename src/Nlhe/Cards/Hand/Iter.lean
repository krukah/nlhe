import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Cards
import Nlhe.Cards.Hand.Min
import Nlhe.Cards.Hand.Size
import Nlhe.Cards.Hand.Ops
import Nlhe.Cards.Hand.Finset

namespace Nlhe

namespace Hand

set_option maxRecDepth 8192 in

/-- The engine's `Iterator for Hand`: a hand is its own iterator, yielding and removing its
lowest card until it is empty. -/
structure
  Iter
  where
    rest : Hand

instance
  :
    Std.Iterator Iter Id Card
  where
    IsPlausibleStep it
      | .yield it' c => it.internalState.rest.min = some c ∧ it'.internalState.rest = it.internalState.rest.remove c
      | .skip _ => False
      | .done => it.internalState.rest.min = none
    step it := pure (match it.internalState.rest.min with
      | none => .deflate ⟨.done, rfl⟩
      | some c => .deflate ⟨.yield ⟨⟨it.internalState.rest.remove c⟩⟩ c, rfl, rfl⟩)

private def
  Iter.finitenessRelation
  :
    Std.Iterators.FinitenessRelation Iter Id
  where
    Rel := InvImage (· < ·) fun it => it.internalState.rest.size
    wf  := InvImage.wf _ Nat.lt_wfRel.wf
    subrelation {it' it} plausible := by
      obtain ⟨step, succ, plausible⟩ := plausible
      cases step with
      | yield after c =>
        cases succ
        obtain ⟨eq, rest⟩ := plausible
        have shrinks := size_remove_lt (min_mem eq)
        rw [← rest] at shrinks
        exact shrinks
      | skip _ => exact plausible.elim
      | done => cases succ

instance
  :
    Std.Iterators.Finite Iter Id
  :=
    .of_finitenessRelation Iter.finitenessRelation

instance
  {n : Type → Type}
  [Monad n]
  :
    Std.IteratorLoop Iter Id n
  :=
    .defaultImplementation

/-- Iterates the cards low to high. -/
def
  iter
    (h : Hand)
  :
    Std.Iter (α := Iter) Card
  :=
    ⟨⟨h⟩⟩

instance
  {m : Type → Type}
  [Monad m]
  :
    ForIn m Hand Card
  :=
    ⟨fun h init f => ForIn.forIn h.iter init f⟩

end Hand
end Nlhe
