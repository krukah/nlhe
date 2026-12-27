import Solver.Exact
import Solver.Leduc.Game
import Solver.Nest
import Solver.Respond
import Solver.Subgame

/-!
What Leduc gives the live solves: its hands, a price for every state, worked out in full, and one action to
treat as if the blueprint had never heard of it.
-/
namespace Solver.Leduc

@[reducible]
def
  holding
  :
    Holding game
  :=
    {
      Hand := Card
      hands := fun state ↦ (Array.finRange 6).filter (state.board? ≠ some ·)
      held := fun state seat ↦ state.hole[seat]
      put := State.put
      clash := fun a b ↦ a = b
    }

/-- What a state pays on average when everyone plays `profile`, which is asked about the state as it is
told. -/
partial def
  value
    {code    : Encoding game}
    (profile : Profile code)
    (twin    : Twin game)
  :
    Row 2
  :=
    match game.node twin.real with
    | .over pays => pays ⟨0⟩
    | .chance more deal =>
      let deals := Vector.ofFn fun i ↦ value profile (twin.deal (deal i) i)
      .ofFn fun seat ↦ Row.total (deals.map (·[seat])) / (more + 1).toFloat
    | .seat who =>
      let info := code.infoOf twin.story who
      let policy := profile.average info
      let kids := Vector.ofFn fun i ↦ value profile (twin.apply (code.edge info i))
      .ofFn fun seat ↦ policy.mean (kids.map (·[seat]))

/-- A trained blueprint as a source. However a seat picks to play on, it plays the blueprint. -/
@[reducible]
def
  trained
    {code    : Encoding game}
    (profile : Profile code)
  :
    Source game 1
  :=
    {
      code
      blueprint := profile
      price := fun twin _ _ ↦ value profile twin
    }

/-- The raise, as if no menu had it. -/
@[reducible]
def
  detours
  :
    Detours game
  :=
    {
      Off := Unit
      augment := fun state _ ↦ game.apply state .raise
      standin := fun _ ↦ .raise
      near := fun _ ↦ false
    }

/-- A policy that takes a queen for a king, asked about each. -/
def
  blur
  :
    Lens code coarse
  :=
    {
      info := fun (seen, rank) ↦ (seen, dull rank)
      edge := fun _ i ↦ some i
    }

end Solver.Leduc
