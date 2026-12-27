import Solver.Game.Twin
import Solver.Nest.Edge

namespace Solver.Nest

variable
  {G       : Game}
  (detours : Detours G)

structure
  State
  where
    twin   : Twin G
    /-- The actions off the menu so far. -/
    strays : Nat := 0
    /-- What was really played from here on, while the hand has gone as the real one did. -/
    script : List (Edge G.Edge detours.Off) := []

variable
  {detours}

/-- The action off the menu that was really taken here, if one was. -/
def
  State.offer
    (state : State detours)
  :
    Option detours.Off
  :=
    match state.script with
    | .off action :: _ => some action
    | _ => none

def
  State.apply
    (state : State detours)
    (edge  : Edge G.Edge detours.Off)
  :
    State detours
  :=
    let script :=
      match state.script with
      | next :: rest => if next = edge then rest else []
      | [] => []
    match edge with
    | .game edge => { state with twin := state.twin.apply edge, script }
    | .off action =>
      {
        twin :=
          .pair (detours.augment state.twin.real action) (some (G.apply state.twin.story (detours.standin action)))
        strays := state.strays + 1
        script
      }

/-- A state to nest a solve in, with the edges that were really played from it. -/
def
  root
    (detours : Detours G)
    (state   : G.State)
    (script  : List (Edge G.Edge detours.Off))
  :
    State detours
  :=
    {
      twin := { real := state }
      script
    }

end Solver.Nest
