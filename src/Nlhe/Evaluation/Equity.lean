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

/-- A sum over the `n`-subsets of a hand's cards is a sum over the length-`n` sublists of its card
list. -/
theorem sum_powersetCard {β : Type} [AddCommMonoid β] (h : Hand) (n : Nat) (f : Hand → β) :
    ∑ v ∈ h.toFinset.powersetCard n, f (Hand.ofFinset v) =
      ((h.cards.sublistsLen n).map fun v => f (Hand.ofList v)).sum := by
  have whole : h.toFinset = h.cards.toFinset := (Hand.toFinset_cards h).symm
  have hands : ∀ l : List Card, Hand.ofFinset (l : Multiset Card).toFinset = Hand.ofList l := fun l =>
    Hand.toFinset_injective (by rw [Hand.toFinset_ofList]; exact Hand.equivFinset.right_inv _)
  rw [Finset.sum_eq_multiset_sum, Finset.powersetCard, Multiset.map_pmap]
  simp only [Multiset.toFinset_eq]
  rw [Multiset.pmap_eq_map _ (fun m : Multiset Card => f (Hand.ofFinset m.toFinset)), whole, List.toFinset_val,
    (Hand.nodup_cards h).dedup, Multiset.powersetCard_coe, Multiset.map_coe, Multiset.sum_coe, List.map_map]
  congr 1
  exact List.map_congr_left fun l _ => congrArg f (hands l)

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

/-- `projected`'s sum over the runout sublists of the unseen cards. -/
private def projectedList (o : Observation) : ℚ :=
  ((o.unseen.cards.sublistsLen (5 - o.board.size)).map fun r => (o.complete (Hand.ofList r)).equity).sum /
    o.runouts.card

@[csimp] theorem projected_eq_projectedList : @projected = @projectedList := by
  funext o
  rw [projected, projectedList, runouts, unseen, sum_powersetCard (f := fun r => (o.complete r).equity)]

end Observation

end Nlhe
