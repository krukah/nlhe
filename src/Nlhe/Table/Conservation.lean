import Nlhe.Table.Act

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
    induction fuel generalizing g with
    | zero => rfl
    | succ fuel ih =>
      simp only [seek]
      split <;> simp [ih]

theorem
  seek_seats
    (fuel : Nat)
    (g    : Game n)
  :
    (seek fuel g).seats = g.seats
  :=
    by
    induction fuel generalizing g with
    | zero => rfl
    | succ fuel ih =>
      simp only [seek]
      split <;> simp [ih]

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

/-- A legal action never commits more than the actor has behind. -/
theorem
  Legal.afford
    {g     : Game n}
    {a     : Action}
    (legal : g.Legal a)
  :
    a.chips ≤ g.actor.stack
  :=
    by
    cases a with
    | draw _ => exact Nat.zero_le _
    | fold => exact Nat.zero_le _
    | check => exact Nat.zero_le _
    | raise chips =>
      simp only [Legal, isAllowed, Bool.and_eq_true, decide_eq_true_eq] at legal
      exact Nat.le_of_lt legal.2
    | shove chips =>
      simp only [Legal, isAllowed, Bool.and_eq_true, beq_iff_eq] at legal
      exact Nat.le_of_eq legal.2
    | call chips =>
      simp only [
        Legal,
        isAllowed,
        mayCall,
        Bool.and_eq_true,
        beq_iff_eq,
        decide_eq_true_eq
      ] at legal
      have := legal.1.2.2
      have := legal.2
      simp only [Action.chips, toShove] at *
      chips
    | blind chips =>
      simp only [Legal, isAllowed, Bool.and_eq_true, beq_iff_eq] at legal
      have eq := legal.2
      simp only [Action.chips, eq, toPost]
      split <;> exact Nat.min_le_right _ _

/-- Chip conservation: no legal action creates or destroys a chip. Every chip in play at the
root is in play at every state below it. -/
theorem
  act_total
    {g     : Game n}
    {a     : Action}
    (legal : g.Legal a)
  :
    (g.act a).total = g.total
  :=
    by
    have afford := legal.afford
    cases a with
    | check => exact nextPlayer_total g
    | fold => exact (nextPlayer_total _).trans (fold_total g)
    | call chips => exact (nextPlayer_total _).trans (bet_total g chips afford)
    | blind chips => exact (nextPlayer_total _).trans (bet_total g chips afford)
    | raise chips => exact (nextPlayer_total _).trans (bet_total g chips afford)
    | shove chips => exact (nextPlayer_total _).trans (bet_total g chips afford)
    | draw cards =>
      simp only [act]
      split
      · rfl
      · exact (nextStreet_total _).trans (nextPlayer_total _)

theorem
  apply_total
    (g     : Game n)
    (a     : Action)
    (legal : g.Legal a)
  :
    (g.apply a legal).total = g.total
  :=
    act_total legal

end Game
end Nlhe
