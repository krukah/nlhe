import Solver.Game.Row
import Solver.Game.Seed

/-!
Numbers per edge of a menu, and the distributions made of them. A `Row k` is indexed by `Fin k`, so an edge
off the menu cannot be looked up; a `Policy k` can only be made by normalising, and only where there is an
edge to play.
-/
namespace Solver

/-- A distribution over the `k` edges of a menu, which has an edge. -/
structure
  Policy
    (k : Nat)
  where
    private mk ::
    mass : Row k
    some : 0 < k

namespace Policy

variable
  {k : Nat}

/-- In proportion to `row`, every entry of it at least `Row.tiny`. -/
def
  matching
    (some : 0 < k)
    (row  : Row k)
  :
    Policy k
  :=
    let mass := row.floor Row.tiny
    let whole := mass.total
    ⟨mass.map (· / whole), some⟩

/-- The value of the menu to who plays this. -/
def
  mean
    (policy : Policy k)
    (values : Row k)
  :
    Float
  :=
    policy.mass.dot values

/-- An edge drawn by its mass. -/
def
  draw
    (policy : Policy k)
    (seed   : Seed)
  :
    Fin k
  :=
    let mark := seed.uniform
    let rec
      go
        (i   : Nat)
        (sum : Float)
      :
        Fin k
      :=
        if more : i + 1 < k then
          let sum := sum + policy.mass[i]
          if mark < sum then ⟨i, by omega⟩ else go (i + 1) sum
        else
          ⟨k - 1, Nat.sub_lt policy.some Nat.one_pos⟩
    go 0 0

end Policy
end Solver
