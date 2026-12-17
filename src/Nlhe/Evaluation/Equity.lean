import Nlhe.Cards.Observation
import Nlhe.Evaluation.Evaluator
import Mathlib.Data.Finset.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Positivity

/-!
# Equity

The engine's `observation.equity()`: against every hole an opponent could hold, two points for a
win and one for a tie, over two points a hole. Stated here as a sum over `Observation.villains`,
with a list twin that walks the same holes through `HandIterator`. Before the
river, equity is the mean of river equity over every runout, a sum of the same shape; the engine
samples that mean (`simulate`).
-/

namespace Nlhe

namespace Observation

/-- Two for a win, one for a tie: the engine's tally of `hero.cmp(&villain)`. -/
def points (hero villain : Strength) : Nat :=
  match compare hero villain with
  | .gt => 2
  | .eq => 1
  | .lt => 0

/-- The cards the observer cannot see. -/
def unseen (o : Observation) : Hand := o.toHand.complement

/-- Points against one opposing hole. -/
def against (o : Observation) (villain : Hole) : Nat :=
  points (Strength.ofHole o.pocket o.board) (Strength.ofHole villain o.board)

/-- Points against every hole an opponent could hold. -/
noncomputable def won (o : Observation) : Nat := ∑ v ∈ o.villains, o.against v

/-- `won` over the holes as the engine walks them, hero evaluated once. -/
private def wonList (o : Observation) : Nat :=
  let hero := Strength.ofHole o.pocket o.board
  (o.villainList.map fun v => points hero (Strength.ofHole v o.board)).sum

@[csimp] theorem won_eq_wonList : @won = @wonList := by
  funext o
  rw [won, ← toFinset_villainList, List.sum_toFinset _ (nodup_villainList o)]
  rfl

/-- How many holes an opponent could hold: the engine's `combinations()`. -/
def pockets (o : Observation) : Nat := (52 - o.toHand.size).choose 2

theorem points_le (hero villain : Strength) : points hero villain ≤ 2 := by
  unfold points; split <;> decide

theorem won_le (o : Observation) : o.won ≤ 2 * o.pockets := by
  rw [won, pockets, ← card_villains, mul_comm, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun _ _ => points_le _ _

/-- Exact equity on the river: the engine's `observation.equity()`. -/
def equity (o : Observation) : ℚ := o.won / (2 * o.pockets)

theorem equity_nonneg (o : Observation) : 0 ≤ o.equity := by
  unfold equity; positivity

theorem equity_le_one (o : Observation) : o.equity ≤ 1 := by
  unfold equity
  rcases Nat.eq_zero_or_pos o.pockets with zero | pos
  · simp [zero]
  · rw [div_le_one (by positivity)]
    exact_mod_cast won_le o

/-! ### Projecting to the river -/

/-- The observation once `runout` joins the board. -/
def complete (o : Observation) (runout : Hand) : Observation := (ofHole? o.pocket (o.board.union runout)).getD o

/-- Every way the board can finish. -/
def runouts (o : Observation) : Finset (Finset Card) := o.unseen.toFinset.powersetCard (5 - o.board.size)

/-- Equity before the river: the mean over every runout of the river equity, the exact value the
engine's `observation.simulate(trials)` samples. -/
def projected (o : Observation) : ℚ := (∑ r ∈ o.runouts, (o.complete (Hand.ofFinset r)).equity) / o.runouts.card

theorem card_runouts (o : Observation) : o.runouts.card = (52 - o.toHand.size).choose (5 - o.board.size) := by
  rw [runouts, Finset.card_powersetCard, ← Hand.size, unseen, Hand.size_complement]

/-- `projected` with the runouts walked by `HandIterator::from((n, observed))`; a full board has
the one empty runout, which the iterator does not yield. -/
private def projectedList (o : Observation) : ℚ :=
  let n := 5 - o.board.size
  (if n = 0 then (o.complete .empty).equity
    else ((HandIterator.of n o.toHand).toList.map fun r => (o.complete r).equity).sum) /
    (52 - o.toHand.size).choose n

@[csimp] theorem projected_eq_projectedList : @projected = @projectedList := by
  funext o
  rw [projected, projectedList, card_runouts, runouts, unseen, Hand.toFinset_complement]
  congr 1
  split
  · next full =>
    rw [full, Finset.powersetCard_zero, Finset.sum_singleton]
    exact congrArg (fun r => (o.complete r).equity) (Hand.toFinset_injective
      ((Hand.equivFinset.right_inv (∅ : Finset Card)).trans Hand.toFinset_empty.symm))
  · next pos => exact HandIterator.sum_toList_of (Nat.pos_of_ne_zero pos) (by omega) _ fun r => (o.complete r).equity

end Observation

end Nlhe
