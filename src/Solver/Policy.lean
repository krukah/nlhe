import Solver.Seed

/-!
Numbers per edge of a menu, and the distributions made of them. A `Row k` is indexed by `Fin k`, so an edge
off the menu cannot be looked up; a `Policy k` can only be made by normalising, and only where there is an
edge to play.
-/
namespace Solver

/-- The least a mass can be: `f32::MIN_POSITIVE`, as the engine has it. -/
def
  tiny
  :
    Float
  :=
    1.17549435e-38

/-- A number for each of `k` edges. -/
abbrev
  Row
    (k : Nat)
  :=
    Vector Float k

namespace Row

variable
  {k : Nat}

def
  total
    (row : Row k)
  :
    Float
  :=
    row.foldl (· + ·) 0

/-- `Σ i, row i * other i`. -/
def
  dot
    (row   : Row k)
    (other : Row k)
  :
    Float
  :=
    Row.total (row.zipWith (· * ·) other)

/-- Every entry, but at least `least`. -/
def
  floor
    (row   : Row k)
    (least : Float)
  :
    Row k
  :=
    row.map (max least)

/-- The first index of the largest entry. -/
def
  best
    (row  : Row k)
    (some : 0 < k)
  :
    Fin k
  :=
    Fin.foldl k (fun top i ↦ if row[top] < row[i] then i else top) ⟨0, some⟩

end Row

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

/-- In proportion to `row`, every entry of it at least `tiny`. -/
def
  matching
    (some : 0 < k)
    (row  : Row k)
  :
    Policy k
  :=
    let mass := row.floor tiny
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
