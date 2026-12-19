import Nlhe.Table.Snap
import Nlhe.Table.Termination
import Nlhe.Table.Termination.Measure
import Nlhe.Table.Payout
import Nlhe.Table.Reachable

/-!
# Every reachable hand is covered

`Showdown.run_sum` needs the largest contribution to belong to a hand still in. Legal play keeps
that true, together with three facts that carry it through a fold:

1. a seat's stake is part of what it spent;
2. a seat betting, or with chips in this street, put in at least as much on earlier streets as any
   other seat;
3. a folded seat has nothing in this street, or less than the top stake;
4. the seat to act is betting while the round is open.

A fold needs a stake below the top one, so the seat holding the top stake spent more than the
folder and is still in. A deal needs the round closed, so every betting seat matched the top stake
and the earlier-street order survives the reset.
-/

namespace Nlhe
namespace Game

variable
  {n : Nat}

/-! ### From the deal to the showdown -/

theorem
  seat_preblind
    (dealer : Fin n)
    (behind : Vector Chips n)
    (holes  : Vector Hole n)
    (i      : Fin n)
  :
    (preblind dealer behind holes).seat i = Seat.sit (holes[i.val]'i.isLt) (behind[i.val]'i.isLt)
  :=
    by
    simp [preblind, seat]

/-- Before the blinds every seat is betting with nothing in. -/
theorem
  sound_preblind
    (dealer : Fin n)
    (behind : Vector Chips n)
    (holes  : Vector Hole n)
  :
    (preblind dealer behind holes).Sound
  :=
    by
    have at_ := seat_preblind dealer behind holes
    refine ⟨⟨fun i => ?_, fun i j _ => ?_, fun i folds => ?_, ⟨dealer, ?_, fun i => ?_⟩⟩, fun _ => ?_⟩
    all_goals first
      |
        rw [actor_eq_seat, at_]
        rfl
      |
        rw [at_] at folds
        cases folds
      | simp [at_, Seat.sit]

/-- A blind keeps the hand sound while its poster is betting. -/
theorem
  Sound.post
    {g     : Game n}
    (sound : g.Sound)
    (bets  : g.actor.state = .betting)
  :
    g.post.Sound
  :=
    Sound.nextPlayer (sound.fair.bet bets _)

/-- The heads-up root, whatever the cards, is sound. -/
theorem
  sound_rootWith
    (holes : Vector Hole 2)
  :
    (rootWith holes).Sound
  :=
    by
    have first := (sound_preblind 0 #v[buyIn, buyIn] holes).post (by
      rw [actor_eq_seat, seat_preblind]
      rfl)
    have tick : (preblind 0 #v[buyIn, buyIn] holes).post.ticker = 1 := rfl
    have untouched : (preblind 0 #v[buyIn, buyIn] holes).post.isEveryoneTouched = false := by
      simp only [isEveryoneTouched, tick]
      split <;> decide
    refine first.post (first.actor ?_)
    unfold isEveryoneAlright isEveryoneCalling
    rw [untouched]
    rfl

/-- Every hand reached from the heads-up root by legal play is zero-sum, unconditionally. -/
theorem
  settlements_zero_sum_of_reachable
    {holes : Vector Hole 2}
    {g     : Game 2}
    (reach : Reachable (rootWith holes) g)
  :
    ∑ i, g.payoff i = 0
  :=
    g.settlements_zero_sum ((sound_rootWith holes).reachable reach).covered

end Game
end Nlhe
