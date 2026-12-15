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

The engine's `observation.equity()`: against every pocket an opponent could hold, two points for a
win and one for a tie, over two points a pocket. Stated here as a sum over the two-card subsets of
the unseen cards, with a list twin that walks `List.sublistsLen` of the unseen cards. Before the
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

/-- Points against a two-card hand, read as a hole: every two-card subset of the unseen cards is
one. -/
def vs (o : Observation) (v : Hand) : Nat := ((Hole.ofHand? v).map o.against).getD 0

/-- Points against every hole the unseen cards hold. -/
def won (o : Observation) : Nat := ∑ v ∈ o.unseen.toFinset.powersetCard 2, o.vs (Hand.ofFinset v)

/-- `won` over the two-card sublists of the unseen cards, hero evaluated once. -/
private def wonList (o : Observation) : Nat :=
  let hero := Strength.ofHole o.pocket o.board
  ((o.unseen.cards.sublistsLen 2).map fun v =>
    ((Hole.ofHand? (Hand.ofList v)).map fun villain => points hero (Strength.ofHole villain o.board)).getD 0).sum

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

@[csimp] theorem won_eq_wonList : @won = @wonList := by
  funext o
  rw [won, wonList, unseen, sum_powersetCard]
  rfl

/-- How many opposing pockets there are. -/
def pockets (o : Observation) : Nat := (o.unseen.toFinset.powersetCard 2).card

theorem pockets_eq (o : Observation) : o.pockets = (52 - o.toHand.size).choose 2 := by
  rw [pockets, Finset.card_powersetCard, unseen, ← Hand.size, Hand.size_complement]

theorem points_le (hero villain : Strength) : points hero villain ≤ 2 := by
  unfold points; split <;> decide

theorem vs_le (o : Observation) (v : Hand) : o.vs v ≤ 2 := by
  unfold vs; cases Hole.ofHand? v <;> simp [against, points_le]

theorem won_le (o : Observation) : o.won ≤ 2 * o.pockets := by
  rw [won, pockets, mul_comm, ← smul_eq_mul]
  exact Finset.sum_le_card_nsmul _ _ _ fun _ _ => vs_le _ _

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
