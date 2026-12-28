import Solver.Leduc.Code
import Solver.Leduc.Holding
import Solver.Leduc.Mix
import Solver.Leduc.Source
import Solver.Range.Reach
import Solver.Subgame.Response

/-!
The live solves held against exact values, which Leduc is small enough to work out.
-/
namespace Solver.Leduc

open Pack

/-- A decision to solve again: a blueprint, and the line that comes to it. -/
structure
  Audit
  where
    blueprint : Profile code
    line      : Line game

namespace Audit

/-- The decision after `played`, for whoever moves there with `card`. -/
def
  after
    (blueprint : Profile code)
    (played    : List Edge)
    (card      : Card)
  :
    Audit
  :=
    let hero : Fin 2 := .ofNat 2 played.length
    let other : Card := if card = 0 then 1 else 0
    let hole := (#v[other, other] : Hole).set hero card
    {
      blueprint
      line := played.foldl Line.play { hero, head := .first hole .start }
    }

variable
  (audit : Audit)

def
  card
  :
    Card
  :=
    audit.line.head.hole[audit.line.hero]

private def
  menu
  :
    Menu Edge
  :=
    code.menu (code.publicOf audit.line.head)

/-- What each edge is worth to the hero, against the blueprint's range, everyone playing the blueprint
after it. -/
private def
  exact
  :
    Mix
  :=
    let source := trained audit.blueprint
    let ranges := audit.blueprint.ranges holding audit.line
    let response : Response source := .at' source holding audit.line.hero audit.line.head ranges
    audit.menu.edges.toList.map fun edge ↦ (edge, response.value (game.apply · edge) ⟨0⟩)

/-- What a mix gives up, against the best edge. -/
def
  loss
    (mix : Mix)
  :
    Float
  :=
    let exact := audit.exact
    exact.foldl (fun top (_, worth) ↦ max top worth) (-1.0 / 0.0)
      - exact.foldl (fun sum (edge, worth) ↦ sum + Mix.of mix edge * worth) 0

/-- What the blueprint does here. -/
def
  trained
  :
    Mix
  :=
    let info := code.infoOf audit.line.head audit.line.hero
    let policy := audit.blueprint.average info
    (List.finRange _).map fun i ↦ (code.edge info i, policy.mass[i])

end Audit
end Solver.Leduc
