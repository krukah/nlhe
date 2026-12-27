import Nlhe.Solve.Nested
import Nlhe.Solve.Story
import Solver.Range.Reach
import Solver.Subgame.Response

/-!
Local best response at a hold'em decision, which tries bets the grid does not have.
-/
namespace Nlhe

variable
  {n      : Nat}
  {r      : Regime}
  {rivals : Nat}

/-- Raises from the least there is, each twice the last, short of all-in. -/
private def
  doubling
    (g : Game (rivals + 1))
  :
    List Chips
  :=
    if g.mayRaise then
      let rec
        go
        :
          Nat → Chips → List Chips
        | 0, _ => []
        | fuel + 1, chips => if chips < g.toShove then chips :: go fuel (2 * chips) else []
      go 64 g.toRaise
    else
      []

/-- The bets to try that are off the grid, and the grid's own. -/
private def
  Story.replies
    (t     : Translation)
    (story : Story r rivals)
  :
    Solver.Menu LiveEdge
  :=
    let g := story.real.game
    let off := ((doubling g).map fun chips ↦ Detour.read r t g (.raise chips) story.real.depth).filter (!·.near)
    let grid := g.choices r story.real.depth
    .ofArray (off.map Solver.Nest.Edge.off ++ grid.map Solver.Nest.Edge.game).toArray (.game .fold)

/-- What the hero should do against rivals who play `blueprint`, as an action to take. -/
def
  respond
    {code      : Solver.Encoding (holdem r rivals)}
    (blueprint : Solver.Profile code)
    (t         : Translation)
    (story     : Story r rivals)
    (hero      : Fin (rivals + 1))
    (seed      : Solver.Seed := ⟨0⟩)
  :
    Action
  :=
    let g := story.real.game
    let response : Solver.Response (nested blueprint) :=
      .at' _ (nestedHoles r rivals) hero (story.root []) (blueprint.ranges (holes r rivals) (story.line hero))
    match response.best (story.replies t) seed with
    | .off detour => detour.action
    | .game e => ((g.actionize e).map g.snap).getD .fold

/-- Check, or else call: how a responder waits for a later street, where a well-read bet wins more than a big one
does early on. -/
def
  Game.wait
    (g : Game n)
  :
    Action
  :=
    if g.isAllowed .check then .check else g.snap (.call g.toCall)

end Nlhe
