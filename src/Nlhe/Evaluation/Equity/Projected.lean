import Nlhe.Evaluation.Equity

namespace Nlhe

namespace Observation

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
