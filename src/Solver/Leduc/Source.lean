import Solver.Leduc.Game
import Solver.Nest.Detours
import Solver.Profile.Source

/-!
What Leduc gives the live solves: its hands, a price for every state, worked out in full, and one action to
treat as if the blueprint had never heard of it.
-/
namespace Solver.Leduc

/-- What a state pays on average when everyone plays `profile`, which is asked about the state as it is
told. -/
private partial def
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

end Solver.Leduc
