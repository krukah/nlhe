import Nlhe.Cards.Observation
import Nlhe.Cards.Observation.Futures
import Nlhe.Evaluation.Evaluator
import Nlhe.Evaluation.Evaluator.Eval
import Nlhe.Evaluation.Evaluator.Strength
import Nlhe.Evaluation.Evaluator.Ranking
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
def
  points
    (hero    : Strength)
    (villain : Strength)
  :
    Nat
  :=
    match compare hero villain with
    | .gt => 2
    | .eq => 1
    | .lt => 0

/-- The cards the observer cannot see. -/
def
  unseen
    (o : Observation)
  :
    Hand
  :=
    o.toHand.complement

/-- Points against one opposing hole. -/
def
  against
    (o       : Observation)
    (villain : Hole)
  :
    Nat
  :=
    points (Strength.ofHole o.pocket o.board) (Strength.ofHole villain o.board)

/-- Points against every hole an opponent could hold. -/
noncomputable def
  won
    (o : Observation)
  :
    Nat
  :=
    ∑ v ∈ o.villains, o.against v

/-- `won` over the holes as the engine walks them, hero evaluated once. -/
private def
  wonList
    (o : Observation)
  :
    Nat
  :=
    let hero := Strength.ofHole o.pocket o.board
    (o.villainList.map fun v => points hero (Strength.ofHole v o.board)).sum

theorem
  won_eq_wonList
    (o : Observation)
  :
    o.won = wonList o
  :=
    by
    rw [won, ← toFinset_villainList, List.sum_toFinset _ (nodup_villainList o)]
    rfl

/-- `won` as one fold over the opponent's two-card hands, straight off the iterator: no list, no
`Hole`, each opponent evaluated from the word of its seven cards. -/
private def
  wonFold
    (o : Observation)
  :
    Nat
  :=
    let hero := Strength.ofHole o.pocket o.board
    (HandIterator.of 2 o.toHand).iter.fold (fun acc x => acc + points hero (Evaluator.eval (x.union o.board))) 0

private theorem
  foldl_holes
    (G : Hand → Nat)
  :
    ∀ (l : List Hand) (acc : Nat), (∀ x ∈ l, x.size = 2) →
      l.foldl (fun acc x => acc + G x) acc = acc + ((l.filterMap Hole.ofHand?).map fun v => G v.toHand).sum
  | [], acc, _ => rfl
  | x :: rest, acc, two => by
    obtain ⟨v, eq⟩ : ∃ v, Hole.ofHand? x = some v :=
      Option.isSome_iff_exists.mp (by simp [Hole.ofHand?, two x List.mem_cons_self])
    rw [List.foldl_cons, foldl_holes G rest _ fun y mem => two y (List.mem_cons_of_mem _ mem), List.filterMap_cons, eq]
    simp only [List.map_cons, List.sum_cons, (Hole.ofHand?_eq_some.mp eq)]
    omega

@[csimp]
theorem
  won_eq_wonFold
  :
    @won = @wonFold
  :=
    by
    funext o
    rw [
      won_eq_wonList,
      wonList,
      wonFold,
      HandIterator.iter,
      ← Std.Iter.foldl_toList
    ]
    change _ = List.foldl _ 0 (HandIterator.of 2 o.toHand).toList
    rw [
      foldl_holes _ _ _ fun x mem => ((HandIterator.mem_toList_of two_pos (by decide) _ _).mp mem).1,
      Nat.zero_add,
      villainList
    ]
    simp only [Strength.ofHole_eq_eval]

/-- How many holes an opponent could hold: the engine's `combinations()`. -/
def
  pockets
    (o : Observation)
  :
    Nat
  :=
    (52 - o.toHand.size).choose 2

theorem
  points_le
    (hero    : Strength)
    (villain : Strength)
  :
    points hero villain ≤ 2
  :=
    by
    unfold points
    split <;> decide

theorem
  won_le
    (o : Observation)
  :
    o.won ≤ 2 * o.pockets
  :=
    by
    rw [
      won,
      pockets,
      ← card_villains,
      mul_comm,
      ← smul_eq_mul
    ]
    exact Finset.sum_le_card_nsmul _ _ _ fun _ _ => points_le _ _

/-- Exact equity on the river: the engine's `observation.equity()`. -/
def
  equity
    (o : Observation)
  :
    ℚ
  :=
    o.won / (2 * o.pockets)

theorem
  equity_nonneg
    (o : Observation)
  :
    0 ≤ o.equity
  :=
    by
    unfold equity
    positivity

theorem
  equity_le_one
    (o : Observation)
  :
    o.equity ≤ 1
  :=
    by
    unfold equity
    rcases Nat.eq_zero_or_pos o.pockets with zero | pos
    · simp [zero]
    · rw [div_le_one (by positivity)]
      exact_mod_cast won_le o

/-! ### Projecting to the river -/

/-- The observation once `runout` joins the board. -/
def
  complete
    (o      : Observation)
    (runout : Hand)
  :
    Observation
  :=
    (ofHole? o.pocket (o.board.union runout)).getD o

/-- Every way the board can finish. -/
def
  runouts
    (o : Observation)
  :
    Finset (Finset Card)
  :=
    o.unseen.toFinset.powersetCard (5 - o.board.size)

/-- Equity before the river: the mean over every runout of the river equity, the exact value the
engine's `observation.simulate(trials)` samples. -/
def
  projected
    (o : Observation)
  :
    ℚ
  :=
    (∑ r ∈ o.runouts, (o.complete (Hand.ofFinset r)).equity) / o.runouts.card

theorem
  card_runouts
    (o : Observation)
  :
    o.runouts.card = (52 - o.toHand.size).choose (5 - o.board.size)
  :=
    by
    rw [
      runouts,
      Finset.card_powersetCard,
      ← Hand.size,
      unseen,
      Hand.size_complement
    ]

/-- `projected` with the runouts walked by `HandIterator::from((n, observed))`; a full board has
the one empty runout, which the iterator does not yield. -/
private def
  projectedList
    (o : Observation)
  :
    ℚ
  :=
    let n := 5 - o.board.size
    (if n = 0 then (o.complete .empty).equity
      else ((HandIterator.of n o.toHand).toList.map fun r => (o.complete r).equity).sum) /
      (52 - o.toHand.size).choose n

theorem
  projected_eq_projectedList
  :
    @projected = @projectedList
  :=
    by
    funext o
    rw [
      projected,
      projectedList,
      card_runouts,
      runouts,
      unseen,
      Hand.toFinset_complement
    ]
    congr 1
    split
    · next full =>
      rw [full, Finset.powersetCard_zero, Finset.sum_singleton]
      exact congrArg (fun r => (o.complete r).equity) (Hand.toFinset_injective
        ((Hand.equivFinset.right_inv (∅ : Finset Card)).trans Hand.toFinset_empty.symm))
    · next pos => exact HandIterator.sum_toList_of (Nat.pos_of_ne_zero pos) (by omega) _ fun r => (o.complete r).equity

/-- `projectedList` with each runout on its own task: `Task.spawn` is the value it computes, so
only the schedule changes. -/
private def
  projectedTasks
    (o : Observation)
  :
    ℚ
  :=
    let n := 5 - o.board.size
    (if n = 0 then (o.complete .empty).equity
      else (((HandIterator.of n o.toHand).toList.map fun r => Task.spawn fun _ => (o.complete r).equity).map
        Task.get).sum) / (52 - o.toHand.size).choose n

@[csimp]
theorem
  projected_eq_projectedTasks
  :
    @projected = @projectedTasks
  :=
    by
    rw [projected_eq_projectedList]
    funext o
    simp only [projectedList, projectedTasks, List.map_map]
    rfl

end Observation

end Nlhe
