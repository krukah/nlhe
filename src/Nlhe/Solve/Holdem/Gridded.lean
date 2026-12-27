import Nlhe.Solve.Holdem
import Nlhe.Solve.Holdem.Buckets
import Nlhe.Solve.Holdem.Hash
import Solver.Game.Encoding

namespace Nlhe

/-- The regret training starts an edge from, in chips. It is far above what one visit moves, so that it lasts for
hundreds of them. -/
private def
  Edge.bias
    (e : Edge)
  :
    Float
  :=
    if e.isFolded then 100 else if e.isShove then 0 else if e.isRaise then 10 else 50

/-- Everyone sees the betting, as far back as `H` remembers it, and each seat its own bucket. -/
@[reducible]
def
  gridded
    (r       : Regime)
    (rivals  : Nat)
    (H       : Type)
    [Hindsight H]
    [DecidableEq H]
    (buckets : Buckets)
  :
    Solver.Encoding (holdem r rivals)
  :=
    {
      Public := Public (rivals + 1) H
      Secret := Abstraction
      menu := fun seen ↦ .ofArray seen.menu.toArray .fold
      publicOf := fun x ↦ .observe r x.game x.past
      secretOf := fun x seat ↦ buckets.of (x.game.seat seat).cards x.game.board.toHand
      prior := Edge.bias
    }

end Nlhe
