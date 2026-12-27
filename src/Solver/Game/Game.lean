import Solver.Game.Node

/-!
Games as the solver sees them. What a node offers depends on what it is: payoffs exist only where the hand is
over, deals only where chance moves, and a mover is always a seat that exists. So nothing here can be asked a
question it has no answer to.
-/
namespace Solver

/-- A game for `rivals + 1` seats. A state carries whatever of its history the game's encodings read. -/
structure
  Game
  where
    rivals   : Nat
    State    : Type
    Edge     : Type
    [edgeEq : DecidableEq Edge]
    node     : State → Node (rivals + 1) State
    /-- The state an edge leads to from a seat's node. -/
    apply    : State → Edge → State
    /-- Whether two edges lead to one state. -/
    same     : State → Edge → Edge → Bool := fun _ a b ↦ a = b
    /-- States past which a solve should not look, though the game goes on. -/
    frontier : State → Bool := fun _ ↦ false

namespace Game

attribute [instance] edgeEq

/-- Everyone at the table. -/
abbrev
  seats
    (G : Game)
  :
    Nat
  :=
    G.rivals + 1

abbrev
  Seat
    (G : Game)
  :
    Type
  :=
    Fin G.seats

/-- What a hand is worth to every seat. -/
abbrev
  Pays
    (G : Game)
  :
    Type
  :=
    Row G.seats

end Game
end Solver
