import Nlhe.Table.Fair.Street
import Nlhe.Table.Fair.Bet
import Nlhe.Table.Fair.Fold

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
    cases a with
    | check => exact Sound.nextPlayer sound.fair
    | fold =>
      obtain ⟨choice, -, may⟩ := legal_fold_iff.mp legal
      simp only [mayFold, toCall, Bool.and_eq_true] at may
      have owes : g.actor.stake < g.maxStake := by
        have := of_decide_eq_true may.2
        chips
      exact Sound.nextPlayer (sound.fair.fold (bets choice) owes)
    | raise chips =>
      obtain ⟨may, -, -⟩ := legal_raise_iff.mp legal
      simp only [mayRaise, Bool.and_eq_true] at may
      exact Sound.nextPlayer (sound.fair.bet (bets may.1) chips)
    | call chips =>
      obtain ⟨choice, -⟩ := legal_call_iff.mp legal
      exact Sound.nextPlayer (sound.fair.bet (bets choice) chips)
    | blind chips =>
      obtain ⟨choice, -⟩ := legal_blind_iff.mp legal
      exact Sound.nextPlayer (sound.fair.bet (bets choice) chips)
    | shove chips =>
      obtain ⟨choice, -⟩ := legal_shove_iff.mp legal
      exact Sound.nextPlayer (sound.fair.bet (bets choice) chips)
    | draw cards =>
      obtain ⟨deal, -⟩ := legal_draw_iff.mp legal
      simp only [Game.act]
      split
      · exact sound
      · simp only [mustDeal, Bool.and_eq_true] at deal
        exact sound.draw deal.2 _

end Game
end Nlhe
