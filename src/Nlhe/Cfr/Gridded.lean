import Nlhe.Info.Public
import Nlhe.Tree.Tree

namespace Nlhe

/-- A node of the abstract game under regime `r`: the state, and the edges that reached it,
nearest first. History lives beside the state, not in it. -/
structure
  Node
    (r : Regime)
    (n : Nat)
  where
    game : Game n
    past : List Edge

namespace Node

variable
  {r : Regime}
  {n : Nat}

/-- The public half of the info set here. -/
def
  info
    (x : Node r n)
  :
    Public n
  :=
    Public.observe r x.game x.past

/-- The edges out of this node: none at a terminal, the deal at a chance node, the menu at a
choice. A chance node whose deck cannot supply the deal has no edge: the engine would panic
there, and replaying a deal that changes nothing would never end. -/
def
  menu
    (x : Node r n)
  :
    List Edge
  :=
    if x.game.mustStop then []
    else if x.game.mustDeal then (if x.game.isAllowed (.draw x.game.runout) then [.draw] else [])
    else x.info.menu

def
  follow
    (x : Node r n)
    (e : Edge)
  :
    Node r n
  :=
    ⟨x.game.follow e, e :: x.past⟩

/-- The abstract root: the heads-up root with no history. -/
def
  root
    (r : Regime)
  :
    Node r 2
  :=
    ⟨.root, []⟩

end Node

/-- The bet-grid game: an edge is a move only where the menu offers it. -/
instance
  (r : Regime)
  (n : Nat)
  :
    Rules (Node r n)
  where
    Move x := { e : Edge // e ∈ x.menu }
    step x m := x.follow m.val

end Nlhe
