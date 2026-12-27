import Solver.Nest.State

/-!
Nested solving: an action really taken that the abstraction has no edge for joins the game, at the one node
where it was taken. The blueprint, which cannot know it, is told of a stand-in.
-/
namespace Solver

/-- The game with the actions in it that were really taken. -/
@[reducible]
def
  Game.nest
    (G       : Game)
    (detours : Detours G)
  :
    Game
  :=
    {
      rivals := G.rivals
      State := Nest.State detours
      Edge := Nest.Edge G.Edge detours.Off
      node := fun state ↦
        match G.node state.twin.real with
        | .over pays => .over pays
        | .chance more deal => .chance more fun i ↦ { state with twin := state.twin.deal (deal i) i }
        | .seat who => .seat who
      apply := Nest.State.apply
      same := fun state a b ↦
        match a, b with
        | .game a, .game b => G.same state.twin.real a b
        | a, b => a = b
      frontier := fun state ↦ G.frontier state.twin.real
    }

end Solver
