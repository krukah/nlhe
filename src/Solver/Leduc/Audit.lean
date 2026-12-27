import Solver.Exploit
import Solver.Leduc.Source

/-!
The live solves held against exact values, which Leduc is small enough to work out.
-/
namespace Solver.Leduc

/-- How often each edge is taken. -/
abbrev
  Mix
  :=
    List (Edge × Float)

namespace Mix

def
  of
    (mix  : Mix)
    (edge : Edge)
  :
    Float
  :=
    (mix.lookup edge).getD 0

/-- The mean of several mixes. -/
def
  mean
    (mixes : Array Mix)
  :
    Mix
  :=
    [.fold, .check, .call, .raise].map fun edge ↦
      (edge, mixes.foldl (fun sum mix ↦ sum + of mix edge) 0 / mixes.size.toFloat)

end Mix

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

def
  start
  :
    State
  :=
    ((audit.line.steps[0]?).map (·.1)).getD audit.line.head

def
  menu
  :
    Menu Edge
  :=
    code.menu (code.publicOf audit.line.head)

/-- What each edge is worth to the hero, against the blueprint's range, everyone playing the blueprint
after it. -/
def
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

/-- What everyone may hold before the line. -/
def
  ranges
  :
    Vector (Range Card) 2
  :=
    audit.blueprint.ranges holding { hero := audit.line.hero, head := audit.start }

def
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

/-- What a local best response wins from here, its hero's rivals following `profile`. -/
partial def
  local'
    {code    : Encoding game}
    (profile : Profile code)
    (line    : Line game)
  :
    Float
  :=
    match game.node line.head with
    | .over pays => (pays ⟨0⟩)[line.hero]
    | .chance more deal =>
      Fin.foldl _ (fun sum i ↦ sum + local' profile (line.move (deal i))) 0 / (more + 1).toFloat
    | .seat who =>
      let info := code.infoOf line.head who
      if who = line.hero then
        let source := Leduc.trained profile
        let response : Response source := .at' source holding who line.head (profile.ranges holding line)
        local' profile (line.play (response.best (code.menu info.1) ⟨0⟩))
      else
        let policy := profile.average info
        policy.mean (.ofFn fun i ↦ local' profile (line.play (code.edge info i)))

/-- What a local best response wins on average over the deals and the seats. -/
def
  localGain
    {code    : Encoding game}
    (profile : Profile code)
  :
    Float
  :=
    let worths := holes.flatMap fun hole ↦
      #[(0 : Fin 2), 1].map fun hero ↦ Task.spawn fun _ ↦ local' profile { hero, head := .first hole .start }
    worths.foldl (fun sum worth ↦ sum + worth.get) 0 / worths.size.toFloat

end Solver.Leduc
