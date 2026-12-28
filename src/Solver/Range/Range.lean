import Solver.Game.Seed

/-!
What each seat may hold, as the others see it: how likely it was, hand by hand, to have played the line it did.
-/
namespace Solver

/-- Hands, and how likely each is, up to scale. -/
abbrev
  Range
    (Hand : Type)
  :=
    Array (Hand × Float)

namespace Range

variable
  {Hand : Type}

private def
  total
    (range : Range Hand)
  :
    Float
  :=
    range.foldl (fun sum held ↦ sum + held.2) 0

/-- A hand drawn by its mass, if any has some. -/
def
  draw
    (range : Range Hand)
    (seed  : Seed)
  :
    Option Hand
  :=
    let whole := range.total
    if 0 < whole then
      let mark := seed.uniform * whole
      let start : Float × Option Hand := (0, none)
      (range.foldl (init := start) fun (sum, found) (hand, mass) ↦
        if sum ≤ mark && 0 < mass then (sum + mass, some hand) else (sum + mass, found)).2
    else
      none

/-- The same hands, their masses summing to one. -/
def
  normalize
    (range : Range Hand)
  :
    Range Hand
  :=
    let whole := range.total
    if 0 < whole then range.map fun (hand, mass) ↦ (hand, mass / whole) else range

end Range
end Solver
