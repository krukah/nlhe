import Nlhe.Cards.HandIterator
import Nlhe.Cards.Observation.OfHole
import Nlhe.Solve.Holdem
import Nlhe.Solve.Holdem.Hash
import Solver.Exact.Grain
import Solver.Nest.Holding

namespace Nlhe

/-- The hole cards. -/
@[reducible]
def
  holes
    (r      : Regime)
    (rivals : Nat)
  :
    Solver.Holding (holdem r rivals)
  :=
    {
      Hand := Hole
      hands := fun x ↦ ((HandIterator.of 2 x.game.board.toHand).toList.filterMap Hole.ofHand?).toArray
      held := fun x seat ↦ (x.game.seat seat).cards
      put := fun x seat hole ↦ { x with game := x.game.deal seat hole }
      clash := fun a b ↦ a.toHand.overlaps b.toHand
    }

/-- Hands told apart up to a change of suits. -/
@[reducible]
def
  bySuits
    {r       : Regime}
    {rivals  : Nat}
    (detours : Solver.Detours (holdem r rivals))
  :
    Solver.Grain ((holes r rivals).nest detours)
  :=
    {
      Key := Option Isomorphism
      key := fun x hole ↦ (Observation.ofHole? hole x.twin.real.game.board.toHand).map .of
    }

end Nlhe
