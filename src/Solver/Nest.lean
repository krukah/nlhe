import Solver.Range
import Solver.Source

/-!
Nested solving: an action really taken that the abstraction has no edge for joins the game, at the one node
where it was taken. The blueprint, which cannot know it, is told of a stand-in.
-/
namespace Solver

/-- Actions off a game's menus, and what a blueprint is told in place of each. -/
structure
  Detours
    (G : Game)
  where
    Off     : Type
    [offEq : DecidableEq Off]
    [offHash : Hashable Off]
    /-- The state the action leads to. -/
    augment : G.State → Off → G.State
    standin : Off → G.Edge
    /-- Whether the action is so close to its stand-in that a menu need not offer both. -/
    near    : Off → Bool

attribute [instance] Detours.offEq Detours.offHash

namespace Nest

/-- An edge of the game, or one it has no name for. -/
inductive
  Edge
    (Inner : Type)
    (Off   : Type)
  where
  | game (edge : Inner)
  | off (action : Off)
  deriving DecidableEq

variable
  {G       : Game}
  (detours : Detours G)

/-- The edge as the blueprint knows it. -/
def
  Edge.canonical
    {detours : Detours G}
  :
    Edge G.Edge detours.Off → G.Edge
  | .game edge => edge
  | .off action => detours.standin action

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

/-- What everyone sees: the action on offer, how many have been taken, and the game as it is and as it is
told. -/
structure
  Public
    (Inner : Type)
    (Off   : Type)
  where
    offer  : Option Off
    strays : Nat
    real   : Inner
    /-- Only where it differs. -/
    told   : Option Inner
  deriving DecidableEq, Hashable

end Nest

/-- The game with the actions in it that were really taken. -/
@[reducible]
def
  Game.nest
    (G       : Game)
    (detours : Detours G)
  :
    Game
  :=
    {
      rivals := G.rivals
      State := Nest.State detours
      Edge := Nest.Edge G.Edge detours.Off
      node := fun state ↦
        match G.node state.twin.real with
        | .over pays => .over pays
        | .chance more deal => .chance more fun i ↦ { state with twin := state.twin.deal (deal i) i }
        | .seat who => .seat who
      apply := Nest.State.apply
      same := fun state a b ↦
        match a, b with
        | .game a, .game b => G.same state.twin.real a b
        | a, b => a = b
      frontier := fun state ↦ G.frontier state.twin.real
    }

/-- The edges of a menu that `offer` does not take the place of. -/
def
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
def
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

/-- The same hands, changed in the state and in its telling alike. -/
@[reducible]
def
  Holding.nest
    {G       : Game}
    (hold    : Holding G)
    (detours : Detours G)
  :
    Holding (G.nest detours)
  :=
    {
      Hand := hold.Hand
      hands := fun state ↦ hold.hands state.twin.real
      held := fun state seat ↦ hold.held state.twin.real seat
      put := fun state seat hand ↦ { state with twin := state.twin.map (hold.put · seat hand) }
      clash := hold.clash
    }

/-- A source for the game with the actions that were really taken. -/
@[reducible]
def
  Source.nest
    {G       : Game}
    {D       : Nat}
    (source  : Source G D)
    (detours : Detours G)
  :
    Source (G.nest detours) D
  :=
    {
      code := source.code.nest detours
      blueprint := source.blueprint.through (Nest.lens source.code detours)
      price := fun twin picks seed ↦ source.price twin.real.twin picks seed
      holds := source.holds
    }

/-- A state to nest a solve in, with the edges that were really played from it. -/
def
  Nest.root
    {G       : Game}
    (detours : Detours G)
    (state   : G.State)
    (script  : List (Nest.Edge G.Edge detours.Off))
  :
    Nest.State detours
  :=
    {
      twin := { real := state }
      script
    }

end Solver
