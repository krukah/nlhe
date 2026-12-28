import Solver.Tree.Tree
import Std.Data.DHashMap

namespace Solver.Tree

variable
  {G    : Game}
  {code : Encoding G}

/-- What the edges of one information set lead to, from each of its nodes, with how likely the others were to
come there. -/
abbrev
  Spots
    (code : Encoding G)
  :=
    Std.DHashMap code.Info
      (fun info ↦ Array (Float × (Fin (code.count info) → Option (Float × Tree code))))

/-- The edge a best response takes at each information set worked out so far. -/
abbrev
  Answers
    (code : Encoding G)
  :=
    Std.DHashMap code.Info (fun info ↦ Fin (code.count info))

/-- The nodes where `hero` moves, by information set. -/
partial def
  spots
    (hero  : G.Seat)
    (reach : Float)
  :
    Tree code → StateM (Spots code) Unit
  | .over _ => return
  | .chance kids => do
    for kid in kids do
      spots hero (reach / kids.size.toFloat) kid
  | .seat who info policy kids => do
    if who = hero then
      modify fun spots ↦ spots.alter info fun nodes ↦ some ((nodes.getD #[]).push (reach, kids))
    for i in Array.finRange (code.count info) do
      if let some (_, kid) := kids i then
        spots hero (if who = hero then reach else reach * policy.mass[i]) kid

end Solver.Tree
