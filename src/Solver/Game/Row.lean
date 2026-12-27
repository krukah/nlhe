import Style

namespace Solver

/-- A number for each of `k` edges. -/
abbrev
  Row
    (k : Nat)
  :=
    Vector Float k

/-- The least a mass can be: `f32::MIN_POSITIVE`, as the engine has it. -/
def
  Row.tiny
  :
    Float
  :=
    1.17549435e-38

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
end Solver
