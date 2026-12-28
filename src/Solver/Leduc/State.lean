import Solver.Leduc.Spot
import Solver.Pack

namespace Solver.Leduc

open Pack

inductive
  State
  where
  | deal
  | first (hole : Hole) (spot : Spot)
  | turn (hole : Hole) (early : Spot)
  | second (hole : Hole) (board : Card) (early : Spot) (spot : Spot)
  | foldFirst (hole : Hole) (spot : Spot)
  | foldSecond (hole : Hole) (board : Card) (early : Spot) (spot : Spot)
  | show (hole : Hole) (board : Card) (early : Spot) (late : Spot)

namespace State

def
  hole
  :
    State → Hole
  | .deal => #v[0, 1]
  | .first hole _ => hole
  | .turn hole _ => hole
  | .second hole _ _ _ => hole
  | .foldFirst hole _ => hole
  | .foldSecond hole _ _ _ => hole
  | .show hole _ _ _ => hole

def
  board?
  :
    State → Option Card
  | .second _ board _ _ => some board
  | .foldSecond _ board _ _ => some board
  | .show _ board _ _ => some board
  | _ => none

/-- The same state, with one seat holding another card. -/
def
  put
    (state : State)
    (seat  : Fin 2)
    (card  : Card)
  :
    State
  :=
    match state with
    | .deal => .deal
    | .first hole spot => .first (hole.set seat card) spot
    | .turn hole early => .turn (hole.set seat card) early
    | .second hole board early spot => .second (hole.set seat card) board early spot
    | .foldFirst hole spot => .foldFirst (hole.set seat card) spot
    | .foldSecond hole board early spot => .foldSecond (hole.set seat card) board early spot
    | .show hole board early late => .show (hole.set seat card) board early late

end State
end Solver.Leduc
