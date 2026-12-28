import Solver.Depth.Edge
import Solver.Depth.State
import Solver.Profile.Source

/-!
Depth-limited solving, after Brown, Sandholm and Amos (2018). Where a solve should look no further, every seat
picks one of `D` ways to play on, unseen by the others, and the hand is priced. The result is a game like any
other: it pays every seat, whoever the solve is walking for.
-/
namespace Solver.Depth

variable
  {G : Game}
  {D : Nat}

/-- The game as far as the horizon. -/
@[reducible]
def
  game
    (source : Source G D)
  :
    Game
  :=
    {
      rivals := G.rivals
      State := State G D
      Edge := Edge G.Edge D
      node := fun state ↦
        match state.phase with
        | .pick next _ => .seat next
        | .priced picks => .over (source.price { real := state.inner } picks)
        | .play =>
          match G.node state.inner with
          | .over pays => .over pays
          | .chance more deal => .chance more fun i ↦ enter (deal i) (state.left - 1)
          | .seat who => .seat who
      apply := fun state edge ↦
        match state.phase, edge with
        | .play, .game edge => enter (G.apply state.inner edge) state.left
        | .pick next made, .pick way => { state with phase := .push next made way }
        | _, _ => state
      same := fun state a b ↦
        match a, b with
        | .game a, .game b => G.same state.inner a b
        | a, b => a = b
    }

end Solver.Depth
