import Solver.Tree.Plan

/-!
A game tree, grown whole or in part. A tree carries the policies it was grown under and the odds each edge was
kept at, so whatever is worked out from it needs no profile to look things up in.
-/
namespace Solver

/-- The part of a game that was kept. -/
inductive
  Tree
    {G    : Game}
    (code : Encoding G)
  where
  | over (pays : G.Pays)
  /-- The deals kept, all as likely. -/
  | chance (kids : Array (Tree code))
  /-- A seat's decision, its policy there, and each edge that was kept, with the odds it was kept at. -/
  | seat
      (who    : G.Seat)
      (info   : code.Info)
      (policy : Policy (code.count info))
      (kids   : Fin (code.count info) → Option (Float × Tree code))

namespace Tree

variable
  {G    : Game}
  {code : Encoding G}

instance
  :
    Inhabited (Tree code)
  :=
    ⟨.chance #[]⟩

/-- The tree at a state. A game that never ends has no whole tree. -/
partial def
  grow
    (plan  : Plan code)
    (seed  : Seed)
    (state : G.State)
  :
    Tree code
  :=
    match G.node state with
    | .over pays => .over (pays seed)
    | .chance more deal =>
      if plan.deals then
        .chance (.ofFn fun i ↦ grow plan (seed.nth i) (deal i))
      else
        .chance #[grow plan (seed.nth 0) (deal (seed.below more))]
    | .seat who =>
      let info := code.infoOf state who
      let next := fun i ↦ G.apply state (code.edge info i)
      let (policy, odds) := plan.move who info fun i ↦ (G.node (next i)).isOver
      let kids := Vector.ofFn fun i ↦ odds[i].map fun p ↦ (p, grow plan (seed.nth i) (next i))
      .seat who info policy kids.get

end Tree
end Solver
