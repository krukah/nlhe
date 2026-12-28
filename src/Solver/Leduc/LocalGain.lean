import Solver.Leduc.Code
import Solver.Leduc.Holding
import Solver.Leduc.Source
import Solver.Range.Reach
import Solver.Subgame.Response

namespace Solver.Leduc

open Pack

/-- What a local best response wins from here, its hero's rivals following `profile`. -/
private partial def
  won
    {code    : Encoding game}
    (profile : Profile code)
    (line    : Line game)
  :
    Float
  :=
    match game.node line.head with
    | .over pays => (pays ⟨0⟩)[line.hero]
    | .chance more deal =>
      Fin.foldl _ (fun sum i ↦ sum + won profile (line.move (deal i))) 0 / (more + 1).toFloat
    | .seat who =>
      let info := code.infoOf line.head who
      if who = line.hero then
        let source := Leduc.trained profile
        let response : Response source := .at' source holding who line.head (profile.ranges holding line)
        won profile (line.play (response.best (code.menu info.1) ⟨0⟩))
      else
        let policy := profile.average info
        policy.mean (.ofFn fun i ↦ won profile (line.play (code.edge info i)))

/-- What a local best response wins on average over the deals and the seats. -/
def
  localGain
    {code    : Encoding game}
    (profile : Profile code)
  :
    Float
  :=
    let worths := holes.flatMap fun hole ↦
      #[(0 : Fin 2), 1].map fun hero ↦ Task.spawn fun _ ↦ won profile { hero, head := .first hole .start }
    worths.foldl (fun sum worth ↦ sum + worth.get) 0 / worths.size.toFloat

end Solver.Leduc
