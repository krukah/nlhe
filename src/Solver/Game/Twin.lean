import Solver.Game.Game

/-!
A state, and the one a blueprint should be asked about in its place. They part when an action that the
blueprint has no word for is told to it as another.
-/
namespace Solver

/-- Two states where the same one moves. -/
def
  Game.Agrees
    (G : Game)
    (a : G.State)
    (b : G.State)
  :
    Prop
  :=
    (G.node a).agrees (G.node b)

instance
  (G : Game)
  (a : G.State)
  (b : G.State)
  :
    Decidable (G.Agrees a b)
  :=
    inferInstanceAs (Decidable (_ = true))

/-- A state as it is and as it is told. A telling that has lost track of who moves is not one, so there is
no way to hold it. -/
structure
  Twin
    (G : Game)
  where
    real : G.State
    told : Option { state : G.State // G.Agrees state real } := none

namespace Twin

variable
  {G : Game}

/-- A state with a telling of it, dropped if they no longer agree on who moves. -/
def
  pair
    (real : G.State)
    (told : Option G.State)
  :
    Twin G
  :=
    {
      real
      told := told.bind fun state ↦ if same : G.Agrees state real then some ⟨state, same⟩ else none
    }

/-- What a blueprint should be asked about. -/
def
  story
    (twin : Twin G)
  :
    G.State
  :=
    (twin.told.map (·.val)).getD twin.real

/-- Both states, moved alike. -/
def
  map
    (twin : Twin G)
    (move : G.State → G.State)
  :
    Twin G
  :=
    .pair (move twin.real) (twin.told.map (move ·.val))

def
  apply
    (twin : Twin G)
    (edge : G.Edge)
  :
    Twin G
  :=
    twin.map (G.apply · edge)

/-- The deal `real` came to, made in the telling too. -/
def
  deal
    (twin : Twin G)
    (real : G.State)
    (i    : Nat)
  :
    Twin G
  :=
    .pair real <| twin.told.bind fun told ↦
      match G.node told.val with
      | .chance more deal => if small : i < more + 1 then some (deal ⟨i, small⟩) else none
      | _ => none

end Twin
end Solver
