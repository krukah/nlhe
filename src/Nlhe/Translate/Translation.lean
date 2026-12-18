import Nlhe.Translate.Lattice
import Nlhe.Translate.Lattice.Bracket
import Nlhe.Translate.Lattice.Snap
import Nlhe.Translate.Lattice.Harmonic
import Nlhe.Translate.Lattice.Exact
import Nlhe.Translate.Translated

namespace Nlhe

/-- The engine's `Translation`: how an off-tree raise maps onto the abstract grid. -/
inductive
  Translation
  where
  /-- The nearest anchor. -/
| snap
  /-- Pseudo-harmonic, randomized [Ganzfried & Sandholm 2013]. -/
  | harmonic
  /-- Pseudo-harmonic, its likelier side. -/
  | phargmax
  /-- An anchor only on an exact hit, else the raise itself [Brown & Sandholm 2018]. -/
  | exact
  deriving DecidableEq, Repr, Inhabited

namespace Translation

/-- Runs the policy: the engine's `resolve`, given the uniform draw `u ∈ [0, 1)` its generator
would make for `harmonic`. -/
def
  resolve
    {P    : Type}
    {F    : Type}
    (t    : Translation)
    (x    : ℚ)
    (l    : Lattice P)
    (free : F)
    (u    : ℚ)
  :
    Translated P F
  :=
    match t with
    | snap => .snap (l.payload (l.snap x))
    | phargmax => .snap (l.payload (l.phargmax x))
    | harmonic => .snap (l.payload (l.harmonic x u))
    | exact => match l.exact x with
      | some a => .snap (l.payload a)
      | none => .free free

/-- Only `exact` ever declines to snap. -/
theorem
  resolve_snap
    {P    : Type}
    {F    : Type}
    {t    : Translation}
    (ne   : t ≠ exact)
    (x    : ℚ)
    (l    : Lattice P)
    (free : F)
    (u    : ℚ)
  :
    ∃ p, t.resolve x l free u = .snap p
  :=
    by
    cases t <;> simp_all [resolve]

instance
  :
    ToString Translation
  where
    toString
      | snap => "snap"
      | harmonic => "harmonic"
      | phargmax => "phargmax"
      | exact => "exact"

end Translation
end Nlhe
