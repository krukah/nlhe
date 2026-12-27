import Solver.Nest.Game
import Solver.Nest.Public
import Solver.Profile.Lens

namespace Solver

/-- The edges of a menu that `offer` does not take the place of. -/
private def
  Detours.keep
    {G       : Game}
    (detours : Detours G)
    (offer   : Option detours.Off)
    (menu    : Menu G.Edge)
  :
    Array G.Edge
  :=
    match offer with
    | some action => if detours.near action then menu.edges.filter (· ≠ detours.standin action) else menu.edges
    | none => menu.edges

/-- The menu with the action on offer at the end of it. -/
private def
  Detours.menu
    {G       : Game}
    (detours : Detours G)
    (offer   : Option detours.Off)
    (menu    : Menu G.Edge)
  :
    Menu (Nest.Edge G.Edge detours.Off)
  :=
    match offer with
    | none => menu.map .game
    | some action => ⟨((detours.keep offer menu).map .game).push (.off action), by simp⟩

@[reducible]
def
  Encoding.nest
    {G       : Game}
    (code    : Encoding G)
    (detours : Detours G)
  :
    Encoding (G.nest detours)
  :=
    {
      Public := Nest.Public code.Public detours.Off
      Secret := code.Secret
      menu := fun seen ↦ detours.menu seen.offer (code.menu seen.real)
      publicOf := fun state ↦
        let real := code.publicOf state.twin.real
        {
          offer := state.offer
          strays := state.strays
          real
          told := (state.twin.told.map (code.publicOf ·.val)).filter (· ≠ real)
        }
      secretOf := fun state seat ↦ code.secretOf state.twin.real seat
      prior := fun
        | .game edge => code.prior edge
        | .off _ => 0
    }

/-- The blueprint is asked about the state as it is told, and of the action off the menu as its stand-in. -/
def
  Nest.lens
    {G       : Game}
    (code    : Encoding G)
    (detours : Detours G)
  :
    Lens (code.nest detours) code
  :=
    {
      info := fun (seen, secret) ↦ (seen.told.getD seen.real, secret)
      edge := fun info i ↦ (code.menu _).find? ((code.nest detours).edge info i).canonical
    }

end Solver
