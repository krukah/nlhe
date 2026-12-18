import Nlhe.Least
import Nlhe.Table.Conservation
import Nlhe.Cfr.Exact
import Nlhe.Table.Termination.Measure
import Nlhe.Table.Termination.Act
import Nlhe.Table.Termination.Act.Before

/-! Every hand ends. Each legal action lowers a six-part rank, compared left to right:

1. streets left to deal — a deal;
2. chips behind — any action that commits a chip;
3. seats still betting — a fold, or an all-in for nothing;
4. seats in the one state a chipless action can still leave — the same, from a seat not betting;
5. ticks until the street has gone around — a check;
6. ticks until the action reaches a seat that owes chips — a check after that.

Nothing is assumed about how the state was reached. -/

namespace Nlhe
namespace Game

variable
  {n : Nat}

/-- No-Limit Hold'em terminates: from any state, every line of legal play is finite. -/
instance
  terminating
  (n : Nat)
  :
    Terminating (Game n)
  where
    wf :=
      Subrelation.wf (r := InvImage order.rel rank)
        (fun {_ _} ⟨m, eq⟩ => eq ▸ act_before m.property)
        (InvImage.wf rank order.wf)

/-- The full game tree below any state: every legal action, every deal, to every showdown. -/
def
  tree
    (g : Game n)
  :
    Tree g
  :=
    Tree.full g

end Game
end Nlhe
