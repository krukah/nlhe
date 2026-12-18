import Nlhe.Table.Act
import Nlhe.Table.Act.Root
import Nlhe.Table.Conservation.Afford

namespace Nlhe
namespace Game

variable
  {n : Nat}

theorem
  sum_set
    (xs : List Nat)
    (i  : Nat)
    (lt : i < xs.length)
    (x  : Nat)
  :
    (xs.set i x).sum + xs[i] = xs.sum + x
  :=
    by
    induction xs generalizing i with
    | nil => simp at lt
    | cons a rest ih =>
      cases i with
      | zero =>
        simp
        omega
      | succ j =>
        have := ih j (by simpa using lt)
        simp
        omega

/-- Rewriting the actor shifts the chips behind by exactly the actor's change. -/
theorem
  setActor_behind
    (g : Game n)
    (f : Seat → Seat)
  :
    (g.setActor f).behind + g.actor.stack = g.behind + (f g.actor).stack
  :=
    by
    have := sum_set (g.seats.toList.map Seat.stack) g.actorIdx.val (by simp) (f g.actor).stack
    simpa [
      setActor,
      behind,
      actor,
      seat,
      Vector.toList_set,
      List.map_set
    ] using this

theorem
  setActor_pot
    (g : Game n)
    (f : Seat → Seat)
  :
    (g.setActor f).pot = g.pot
  :=
    rfl

theorem
  seek_pot
    (fuel : Nat)
    (g    : Game n)
  :
    (seek fuel g).pot = g.pot
  :=
    by
    rw [seek_eq_ticker]

theorem
  seek_seats
    (fuel : Nat)
    (g    : Game n)
  :
    (seek fuel g).seats = g.seats
  :=
    by
    rw [seek_eq_ticker]

/-- Passing the action moves no chips. -/
theorem
  nextPlayer_total
    (g : Game n)
  :
    g.nextPlayer.total = g.total
  :=
    by
    unfold nextPlayer
    split
    · rfl
    · simp [total, behind, seek_pot, seek_seats]

theorem
  setActor_state_total
    (g     : Game n)
    (state : State)
  :
    (g.setActor (·.withState state)).total = g.total
  :=
    by
    have kept := setActor_behind g (·.withState state)
    have same : (g.actor.withState state).stack = g.actor.stack := rfl
    rw [same] at kept
    simp only [total, setActor_pot]
    chips

theorem
  allIn_total
    (g : Game n)
  :
    g.allIn.total = g.total
  :=
    by
    unfold allIn
    split
    · exact setActor_state_total g .shoving
    · rfl

/-- A bet the actor can afford moves chips from a stack to the pot. -/
theorem
  bet_total
    (g      : Game n)
    (chips  : Chips)
    (afford : chips ≤ g.actor.stack)
  :
    (g.bet chips).total = g.total
  :=
    by
    have moved :
        (g.setActor (·.bet chips)).behind + g.actor.stack
          = g.behind + (g.actor.stack - chips) :=
      setActor_behind g (·.bet chips)
    rw [bet, allIn_total]
    change (g.setActor (·.bet chips)).pot + chips + (g.setActor (·.bet chips)).behind = g.pot + g.behind
    rw [setActor_pot]
    chips

/-- Folding moves no chips. -/
theorem
  fold_total
    (g : Game n)
  :
    g.fold.total = g.total
  :=
    setActor_state_total g .folding

/-- Clearing the street's stakes moves no chips. -/
theorem
  nextStreet_total
    (g : Game n)
  :
    g.nextStreet.total = g.total
  :=
    by
    have same : Seat.stack ∘ Seat.resetStake = Seat.stack := rfl
    simp [
      nextStreet,
      total,
      behind,
      Vector.toList_map,
      List.map_map,
      same
    ]

end Game
end Nlhe
