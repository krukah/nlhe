import Nlhe.Solve.Rollout
import Nlhe.Solve.Story

/-!
Playing on a clock: the decision a hand has come to, solved from the start of its street over a blueprint, with
exact hands and the bets that were really made.
-/
namespace Nlhe

variable
  {r      : Regime}
  {rivals : Nat}

/-- What a live solve reads: a blueprint with the bets of this hand in it. -/
@[reducible]
def
  nested
    {code      : Solver.Encoding (holdem r rivals)}
    (blueprint : Solver.Profile code)
  :
    Solver.Source ((holdem r rivals).nest (offGrid r rivals)) Bias.count
  :=
    (trained blueprint).nest (offGrid r rivals)

/-- The hole cards, in a hand with bets off the grid. -/
abbrev
  nestedHoles
    (r      : Regime)
    (rivals : Nat)
  :
    Solver.Holding ((holdem r rivals).nest (offGrid r rivals))
  :=
    (holes r rivals).nest (offGrid r rivals)

/-- A live solve and the sights that it knows hands by. -/
structure
  Spot
    {code      : Solver.Encoding (holdem r rivals)}
    (blueprint : Solver.Profile code)
    (grain     : Solver.Grain (nestedHoles r rivals))
  where
    sights  : Solver.Sights (nested blueprint) (nestedHoles r rivals) grain
    subgame : Solver.Subgame ((nested blueprint).exact sights) (nestedHoles r rivals)

namespace Spot

variable
  {code      : Solver.Encoding (holdem r rivals)}
  {blueprint : Solver.Profile code}
  {grain     : Solver.Grain (nestedHoles r rivals)}

/-- The solve of the decision `story` has come to, by a hero whose `diary` says what it did where it did not
follow the blueprint. -/
def
  enter
    (blueprint : Solver.Profile code)
    (grain     : Solver.Grain (nestedHoles r rivals))
    (story     : Story r rivals)
    (hero      : Fin (rivals + 1))
    (diary     : Solver.Diary Hole := fun _ ↦ none)
    (seed      : Solver.Seed := ⟨0⟩)
  :
    Spot blueprint grain
  :=
    let start := story.rewind story.opening
    let line := story.script story.opening
    let root := start.root line
    {
      sights := .at' (nested blueprint) grain root
      subgame := {
        entry := { hero, root, line }
        ranges := blueprint.ranges (holes r rivals) (start.line hero) diary
        seed
      }
    }

/-- What a ledger makes of the decision, for a hand the hero may hold. -/
def
  harvest
    (spot   : Spot blueprint grain)
    (ledger : Solver.Ledger (Solver.Depth.code ((nested blueprint).exact spot.sights)))
    (hole   : Hole)
  :
    Option (Solver.Harvest LiveEdge)
  :=
    spot.subgame.harvest ledger (spot.sights.of hole)

/-- So many trees, and what they make of the decision for one hand. -/
def
  solve
    (spot  : Spot blueprint grain)
    (trees : Nat)
    (hole  : Hole)
  :
    Option (Solver.Harvest LiveEdge)
  :=
    spot.harvest (spot.subgame.solve trees) hole

end Spot
end Nlhe
