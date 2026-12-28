import Solver.Depth.Phase
import Solver.Game.Game

namespace Solver.Depth

structure
  State
    (G : Game)
    (D : Nat)
  where
    inner : G.State
    /-- The deals still to look past. -/
    left  : Nat
    phase : Phase G.seats D

variable
  {G : Game}
  {D : Nat}

/-- Whether a solve with so many deals left should look no further. -/
private def
  halts
    (inner : G.State)
    (left  : Nat)
  :
    Bool
  :=
    match G.node inner with
    | .over _ => false
    | .chance .. => left = 0 || G.frontier inner
    | .seat _ => G.frontier inner

/-- A state come to in play. -/
def
  enter
    (inner : G.State)
    (left  : Nat)
  :
    State G D
  :=
    {
      inner
      left
      phase := if halts inner left then .pick 0 #v[] else .play
    }

end Solver.Depth
