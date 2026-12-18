import Nlhe.Table.Fair.Street

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- A hand in legal play: fair seats, and a betting seat to act while the round is open. -/
structure
  Sound
    (g : Game n)
  :
    Prop
  where
    fair  : g.Fair
    actor : g.isEveryoneAlright = false → g.actor.state = .betting

theorem
  Sound.nextPlayer
    {g    : Game n}
    (fair : g.Fair)
  :
    g.nextPlayer.Sound
  :=
    ⟨fair.congr (seat_nextPlayer g), actor_nextPlayer g⟩

/-- A deal keeps the hand sound: the round it closes was matched, and the new one starts at a
betting seat. -/
theorem
  Sound.draw
    {g      : Game n}
    (sound  : g.Sound)
    (closed : g.isEveryoneAlright = true)
    (board  : Board)
  :
    ((g.reveal' board).nextPlayer.nextStreet).Sound
  :=
    by
    set h := g.reveal' board
    refine ⟨(sound.fair.nextStreet closed).congr fun i => ?_, fun open_ => ?_⟩
    · rw [seat_nextStreet, seat_nextStreet, seat_nextPlayer]
      rfl
    · cases alright : h.isEveryoneAlright
      · have := nextPlayer_actor h (exists_betting h alright) alright
        rw [actor_eq_seat, seat_nextStreet]
        exact this
      · have same : h.nextPlayer = h := by
          unfold Game.nextPlayer
          rw [alright]
          rfl
        rw [same, isEveryoneAlright_nextStreet alright rfl] at open_
        cases open_

/-! ### Legal play -/

/-- Every legal action keeps the hand sound. -/
theorem
  Sound.act
    {g     : Game n}
    (sound : g.Sound)
    {a     : Action}
    (legal : g.Legal a)
  :
    (g.act a).Sound
  :=
    by
    have bets : g.isChoice = true → g.actor.state = .betting := fun choice => sound.actor (not_alright choice)
    have bare := legal
    unfold Legal isAllowed at legal
    cases a with
    | check => exact Sound.nextPlayer sound.fair
    | fold =>
      simp only [mayFold, toCall, Bool.and_eq_true] at legal
      have owes : g.actor.stake < g.maxStake := by
        have := of_decide_eq_true legal.2.2
        chips
      exact Sound.nextPlayer (sound.fair.fold (bets legal.1.1) owes)
    | raise chips =>
      simp only [mayRaise, Bool.and_eq_true] at legal
      exact Sound.nextPlayer (sound.fair.bet (bets legal.1.1.1) chips)
    | call chips | blind chips | shove chips =>
      simp only [Bool.and_eq_true] at legal
      first
      | exact Sound.nextPlayer (sound.fair.bet (bets legal.1.1.1) chips)
      | exact Sound.nextPlayer (sound.fair.bet (bets legal.1.1) chips)
    | draw cards =>
      simp only [Game.act]
      split
      · exact sound
      · simp only [mustDeal, Bool.and_eq_true] at legal
        exact sound.draw legal.1.1.1.2 _

end Game
end Nlhe
