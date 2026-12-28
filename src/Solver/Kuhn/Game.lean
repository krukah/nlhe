import Solver.Game.Game
import Solver.Kuhn.State

/-!
Kuhn poker with two suits, so that a showdown can tie.
-/
namespace Solver.Kuhn

open Pack

abbrev
  game
  :
    Game
  :=
    {
      rivals := 1
      State
      Edge
      node := fun
        | .deal => .ofDeals (holes.map (.play · .start)) (.over fun _ ↦ #v[0, 0])
        | .play _ .start => .seat 0
        | .play _ .check => .seat 1
        | .play _ .bet => .seat 1
        | .play _ .checkBet => .seat 0
        | .fold who => .over fun _ ↦ .ofFn fun seat ↦ if seat = who then -1 else 1
        | .show hole stake => .over fun _ ↦ settle stake (compare (rank hole[0]) (rank hole[1]))
      apply := fun
        | .play hole .start, .check => .play hole .check
        | .play hole .start, .bet => .play hole .bet
        | .play hole .check, .check => .show hole 1
        | .play hole .check, .bet => .play hole .checkBet
        | .play hole .bet, .call => .show hole 2
        | .play hole .checkBet, .call => .show hole 2
        | .play _ .bet, .fold => .fold 1
        | .play _ .checkBet, .fold => .fold 0
        | state, _ => state
    }

end Solver.Kuhn
