import Nlhe.Evaluation.Evaluator
import Nlhe.Evaluation.Evaluator.Strength
import Nlhe.Evaluation.Evaluator.Key
import Nlhe.Evaluation.Evaluator.KeyWord

namespace Nlhe

namespace Evaluator

private theorem
  keyWord_empty
  :
    keyWord Hand.empty = 0
  :=
    by
    decide

/-- Evaluates any hand on words, the empty one to the lowest strength. -/
def
  eval
    (h : Hand)
  :
    Strength
  :=
    Strength.ofKey (keyWord h).toNat (if held : h.size ≠ 0 then ⟨_, (key_of h held).trans (toNat_keyWord h).symm⟩
      else ⟨Strength.mk default .empty, by
        have empty : h = Hand.empty := Hand.toFinset_injective
          (by
            rw [Hand.toFinset_empty]
            exact Finset.card_eq_zero.mp (Decidable.not_not.mp held))
        rw [empty, keyWord_empty]
        rfl⟩)

theorem
  of_eq_eval
    (h    : Hand)
    (held : h.size ≠ 0)
  :
    Strength.of h held = eval h
  :=
    Strength.key_injective (by rw [eval, Strength.key_ofKey, key_of, toNat_keyWord])

end Evaluator

/-- A hole and a board: what every showdown evaluates. -/
def
  Strength.ofHole
    (hole  : Hole)
    (board : Hand)
  :
    Strength
  :=
    .of (hole.toHand.union board) fun empty => by
      have : hole.toHand.toFinset ⊆ (hole.toHand.union board).toFinset := by
        rw [Hand.toFinset_union]
        exact Finset.subset_union_left
      have := Finset.card_le_card this
      rw [← Hand.size, ← Hand.size, hole.size_toHand, empty] at this
      omega

theorem
  Strength.ofHole_eq_eval
    (hole  : Hole)
    (board : Hand)
  :
    Strength.ofHole hole board = Evaluator.eval (hole.toHand.union board)
  :=
    Evaluator.of_eq_eval _ _

end Nlhe
