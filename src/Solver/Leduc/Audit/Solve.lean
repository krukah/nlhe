import Solver.Exact.Source
import Solver.Leduc.Audit
import Solver.Nest.Holding
import Solver.Nest.Source
import Solver.Subgame.Subgame

namespace Solver.Leduc

open Pack

namespace Audit

variable
  (audit : Audit)

private def
  start
  :
    State
  :=
    ((audit.line.steps[0]?).map (·.1)).getD audit.line.head

/-- What everyone may hold before the line. -/
private def
  ranges
  :
    Vector (Range Card) 2
  :=
    audit.blueprint.ranges holding { hero := audit.line.hero, head := audit.start }

private def
  edges
  :
    List Edge
  :=
    audit.line.steps.toList.map (·.2)

/-- What a solve says that is told hands by what the blueprint knows, and looks past so many deals. -/
def
  plain
    (deals : Nat)
    (trees : Nat)
    (seed  : Seed)
  :
    Mix
  :=
    let subgame : Subgame (Leduc.trained audit.blueprint) holding :=
      {
        entry := { hero := audit.line.hero, root := audit.start, line := audit.edges }
        ranges := audit.ranges
        deals
        seed
      }
    match subgame.harvest (subgame.solve trees) (rank audit.card) with
    | none => []
    | some harvest => harvest.reaped.toList.map fun reaped ↦ (reaped.edge, reaped.policy)

/-- What the live stack says: exact hands over a nested game over the blueprint. When `stray`, the last raise
of the line is taken for an action the blueprint does not know. -/
def
  nested
    (stray : Bool)
    (grain : Grain (holding.nest detours))
    (trees : Nat)
    (seed  : Seed)
  :
    Mix
  :=
    let script : List (Nest.Edge Edge Unit) :=
      audit.edges.zipIdx.map fun (edge, nth) ↦
        if stray && nth + 1 = audit.edges.length then .off () else .game edge
    let root := Nest.root detours audit.start script
    let source := (Leduc.trained audit.blueprint).nest detours
    let sights : Sights source (holding.nest detours) grain := .at' source grain root
    let subgame : Subgame (source.exact sights) (holding.nest detours) :=
      {
        entry := { hero := audit.line.hero, root, line := script }
        ranges := audit.ranges
        seed
      }
    match subgame.harvest (subgame.solve trees) (sights.of audit.card) with
    | none => []
    | some harvest => harvest.reaped.toList.map fun reaped ↦ (reaped.edge.canonical, reaped.policy)

/-- The mean of four solves with different seeds. -/
def
  settled
    (solve : Seed → Mix)
  :
    Mix
  :=
    .mean ((Array.range 4).map fun seed ↦ solve ⟨.ofNat seed⟩)

end Audit
end Solver.Leduc
