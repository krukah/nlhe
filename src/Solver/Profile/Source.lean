import Solver.Game.Twin
import Solver.Profile.Profile

/-!
What a live solve draws on: how to tell its states apart, a finished blueprint, and a price for stopping
early. Each layer over a blueprint is a function from sources to sources.
-/
namespace Solver

/-- `D` is the number of ways of playing on that a price is quoted for, so a solve cannot offer a seat one
that nobody can price. -/
structure
  Source
    (G : Game)
    (D : Nat)
  where
    code      : Encoding G
    blueprint : Profile code
    /-- What every seat gets when each plays on from here in the way it picked. The state may be any, the last
    of a hand included. -/
    price     : Twin G → Vector (Fin D) G.seats → Seed → G.Pays
    /-- How many deals `code` holds past, or `none` if it holds past them all. -/
    holds     : Option Nat := none

end Solver
