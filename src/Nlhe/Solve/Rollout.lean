import Nlhe.Solve.Holdem
import Nlhe.Solve.Rollout.Bias
import Nlhe.Table.Retell
import Solver.Profile.Source

/-!
What a solve is told of the hand past its horizon: one hand played out by the blueprint, each seat leaning the
way it picked.
-/
namespace Nlhe

variable
  {r      : Regime}
  {rivals : Nat}

/-- One hand played out from here. The blueprint is asked about the state as it is told, and its answer is made
to mean the same thing at the real one. Once nobody has a decision left, the board is run out `runouts` times
rather than once. -/
partial def
  rollout
    {code      : Solver.Encoding (holdem r rivals)}
    (blueprint : Solver.Profile code)
    (runouts   : Nat)
    (picks     : Vector (Fin Bias.count) (rivals + 1))
    (twin      : Solver.Twin (holdem r rivals))
    (seed      : Solver.Seed)
  :
    (holdem r rivals).Pays
  :=
    match (holdem r rivals).node twin.real with
    | .over pays => pays seed
    | .chance more deal =>
      let play := fun seed : Solver.Seed ↦
        let i := (seed.nth 0).below more
        rollout blueprint 1 picks (twin.deal (deal i) i) (seed.nth 1)
      if twin.real.game.seats.any (·.state = .betting) then
        play seed
      else
        let sum := (List.range runouts).foldl (init := (.replicate _ 0 : Vector Float (rivals + 1))) fun sum nth ↦
          sum.zipWith (· + ·) (play (seed.nth nth))
        sum.map (· / runouts.toFloat)
    | .seat who =>
      let info := code.infoOf twin.story who
      let policy := blueprint.average info
      let bias := Bias.ofFin picks[who]
      let lean : Solver.Policy _ :=
        .matching policy.some (.ofFn fun i ↦ policy.mass[i] * bias.tilt (code.edge info i))
      let e := code.edge info (lean.draw (seed.nth 0))
      let real := twin.real.game.reply twin.story.game e
      let next := .pair ⟨twin.real.game.follow real, e :: twin.real.past⟩ (twin.told.map (·.val.follow e))
      rollout blueprint runouts picks next (seed.nth 1)

/-- A trained blueprint as something to solve over. -/
@[reducible]
def
  trained
    {code      : Solver.Encoding (holdem r rivals)}
    (blueprint : Solver.Profile code)
  :
    Solver.Source (holdem r rivals) Bias.count
  :=
    {
      code
      blueprint
      price := fun twin picks seed ↦ rollout blueprint 16 picks twin seed
    }

end Nlhe
