import Nlhe.History.Perfect
import Nlhe.Solve.Detour
import Solver.Subgame

/-!
A hand really played, as the solver needs it told: the states it went through with the edges they read as, and
where a solve of its last decision should start.
-/
namespace Nlhe

deriving instance DecidableEq for Game

variable
  {rivals : Nat}

/-- One action of a hand: the state before it, that state as a blueprint should be asked about it, and how the
action reads. -/
structure
  Beat
    (r      : Regime)
    (rivals : Nat)
  where
    real   : Node r (rivals + 1)
    told   : Node r (rivals + 1)
    detour : Detour

/-- A hand read through: its actions, and the state they came to. -/
structure
  Story
    (r      : Regime)
    (rivals : Nat)
  where
    beats : Array (Beat r rivals) := #[]
    real  : Node r (rivals + 1)
    told  : Node r (rivals + 1)

namespace Story

variable
  {r : Regime}

/-- One more action. Only the last bet is retold: over a whole line the chips would drift until the two
disagreed on whose turn it is. -/
def
  push
    (t     : Translation)
    (story : Story r rivals)
    (a     : Action)
  :
    Story r rivals
  :=
    let detour := Detour.read r t story.real.game a story.real.depth
    let past := detour.edge :: story.real.past
    let real := story.real.game.act a
    {
      beats := story.beats.push { real := story.real, told := story.told, detour }
      real := ⟨real, past⟩
      told := ⟨real.retold story.real.game detour.edge, past⟩
    }

/-- A hand from its root. -/
def
  read
    (r       : Regime)
    (t       : Translation)
    (root    : Game (rivals + 1))
    (actions : List Action)
  :
    Story r rivals
  :=
    actions.foldl (push t) { real := ⟨root, []⟩, told := ⟨root, []⟩ }

/-- A hand as one seat saw it. -/
def
  ofWitness
    (r : Regime)
    (t : Translation)
    (w : Witness (rivals + 1))
  :
    Story r rivals
  :=
    read r t (Recall.root w) w.actions

/-- The decisions of a hand, each in the state a blueprint should be asked about. -/
def
  line
    (story : Story r rivals)
    (hero  : Fin (rivals + 1))
  :
    Solver.Line (holdem r rivals)
  :=
    {
      hero
      steps := story.beats.filterMap fun beat ↦
        if beat.detour.edge.isChoice then some (beat.told, beat.detour.edge) else none
      head := story.real
    }

/-- How many actions came before this street's first. -/
def
  opening
    (story : Story r rivals)
  :
    Nat
  :=
    story.beats.size - (story.real.past.takeWhile Edge.isChoice).length

/-- The hand after its first `steps` actions. -/
def
  rewind
    (story : Story r rivals)
    (steps : Nat)
  :
    Story r rivals
  :=
    match story.beats[steps]? with
    | some beat => { beats := story.beats.take steps, real := beat.real, told := beat.told }
    | none => story

/-- The state of a nested solve that starts here, in a hand that went on as `script`. -/
def
  root
    (story  : Story r rivals)
    (script : List LiveEdge)
  :
    Solver.Nest.State (offGrid r rivals)
  :=
    {
      twin := .pair story.real (if story.told.game = story.real.game then none else some story.told)
      script
    }

/-- What was played from the action after `steps` on. -/
def
  script
    (story : Story r rivals)
    (steps : Nat)
  :
    List LiveEdge
  :=
    (story.beats.toList.drop steps).map fun beat ↦ beat.detour.live beat.real.game

/-- How a blueprint plays a hand where the story has come to: what each edge of its menu does at the real state,
and how often. -/
def
  strategy
    {code      : Solver.Encoding (holdem r rivals)}
    (blueprint : Solver.Profile code)
    (story     : Story r rivals)
    (seat      : Fin (rivals + 1))
    (hole      : Hole)
  :
    List (Action × Float)
  :=
    let info := code.infoOf ((holes r rivals).put story.told seat hole) seat
    let policy := blueprint.average info
    let g := story.real.game
    (List.finRange _).foldl (init := []) fun played i ↦
      let action := ((g.actionize (g.reply story.told.game (code.edge info i))).map g.snap).getD .fold
      let mass := (played.lookup action).getD 0 + policy.mass[i]
      (action, mass) :: played.filter (·.1 ≠ action)

end Story
end Nlhe
