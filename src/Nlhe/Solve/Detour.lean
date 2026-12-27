import Nlhe.Solve.Holdem
import Nlhe.Solve.Holdem.Hash
import Nlhe.Table.Read
import Solver.Nest.Edge

/-!
A bet that the grid does not have, let into a solve at the node where it was made.
-/
namespace Nlhe

/-- An action, the edge a blueprint is told of in its place, and whether the edge was close enough to be it. -/
structure
  Detour
  where
    action : Action
    edge   : Edge
    near   : Bool
  deriving DecidableEq, Hashable

variable
  {n : Nat}

/-- An edge a live solve can offer. -/
abbrev
  LiveEdge
  :=
    Solver.Nest.Edge Edge Detour

/-- An action as the grid knows it. -/
def
  Detour.read
    (r     : Regime)
    (t     : Translation)
    (g     : Game n)
    (a     : Action)
    (depth : Nat)
  :
    Detour
  :=
    {
      action := a
      edge := g.approximate r t a depth
      near := !g.strays r a depth
    }

/-- The action as an edge of the game, if the edge it reads as does the same thing here. -/
def
  Detour.live
    (detour : Detour)
    (g      : Game n)
  :
    LiveEdge
  :=
    if (g.actionize detour.edge).map g.snap = some detour.action then .game detour.edge else .off detour

@[reducible]
def
  offGrid
    (r      : Regime)
    (rivals : Nat)
  :
    Solver.Detours (holdem r rivals)
  :=
    {
      Off := Detour
      augment := fun x detour ↦ ⟨x.game.act detour.action, detour.edge :: x.past⟩
      standin := Detour.edge
      near := Detour.near
    }

end Nlhe
