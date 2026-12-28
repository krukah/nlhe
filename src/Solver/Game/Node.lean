import Solver.Game.Row
import Solver.Game.Seed

namespace Solver

/-- What happens next at a state of a game for `n`. -/
inductive
  Node
    (n     : Nat)
    (State : Type)
  where
  /-- The hand is over, and pays every seat. What it pays may take a draw to settle. -/
  | over (pays : Seed → Row n)
  /-- Chance picks one of `more + 1` states, all as likely. -/
  | chance (more : Nat) (deal : Fin (more + 1) → State)
  /-- A seat picks an edge. -/
  | seat (who : Fin n)

namespace Node

variable
  {n     : Nat}
  {State : Type}

/-- Whether the same one moves at both. -/
def
  agrees
    {Other : Type}
  :
    Node n State → Node n Other → Bool
  | .over _, .over _ => true
  | .chance more _, .chance other _ => more = other
  | .seat who, .seat other => who = other
  | _, _ => false

def
  isOver
  :
    Node n State → Bool
  | .over _ => true
  | _ => false

/-- Chance picks one of `deals`, or the node is `other` if there are none. -/
def
  ofDeals
    (deals : Array State)
    (other : Node n State)
  :
    Node n State
  :=
    match size : deals.size with
    | 0 => other
    | more + 1 => .chance more fun i ↦ deals[i]

def
  who?
  :
    Node n State → Option (Fin n)
  | .seat who => some who
  | _ => none

end Node
end Solver
