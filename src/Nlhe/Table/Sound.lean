import Nlhe.Table.Fair.Street
import Nlhe.Table.Fair.Street.Next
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
      · rw [nextPlayer_of_alright alright, isEveryoneAlright_nextStreet alright rfl] at open_
        cases open_

/-! ### Legal play -/

/-- A wager by the player to act keeps the hand sound. -/
theorem
  Sound.bet
    {g      : Game n}
    (sound  : g.Sound)
    (choice : g.isChoice = true)
    (chips  : Chips)
  :
    (g.bet chips).nextPlayer.Sound
  :=
    Sound.nextPlayer (sound.fair.bet (sound.actor (not_alright choice)) chips)

/-- A fold by the player to act, owing chips, keeps the hand sound. -/
theorem
  Sound.fold
    {g      : Game n}
    (sound  : g.Sound)
    (choice : g.isChoice = true)
    (may    : g.mayFold = true)
  :
    g.fold.nextPlayer.Sound
  :=
    Sound.nextPlayer (sound.fair.fold (sound.actor (not_alright choice)) (toCall_pos_iff.mp (mayFold_iff.mp may).2))

/-- A deal, when the hand must deal, keeps the hand sound. -/
theorem
  Sound.act_draw
    {g     : Game n}
    (sound : g.Sound)
    {cards : Hand}
    (deal  : g.mustDeal = true)
  :
    (g.act (.draw cards)).Sound
  :=
    by
    simp only [Game.act]
    split
    · exact sound
    · exact sound.draw (mustDeal_iff.mp deal).2 _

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
    cases a with
    | check => exact Sound.nextPlayer sound.fair
    | fold =>
      obtain ⟨choice, -, may⟩ := legal_fold_iff.mp legal
      exact sound.fold choice may
    | raise chips =>
      obtain ⟨may, -, -⟩ := legal_raise_iff.mp legal
      exact sound.bet (mayRaise_iff.mp may).1 chips
    | call chips => exact sound.bet (legal_call_iff.mp legal).1 chips
    | blind chips => exact sound.bet (legal_blind_iff.mp legal).1 chips
    | shove chips => exact sound.bet (legal_shove_iff.mp legal).1 chips
    | draw cards => exact sound.act_draw (legal_draw_iff.mp legal).1

end Game
end Nlhe
