import Nlhe.Translate.Lattice

namespace Nlhe

namespace Lattice

variable
  {P : Type}
  (l : Lattice P)

/-- The engine's `Bracket`: the anchors either side of an observation, equal when it clamps at
an end. -/
structure
  Bracket
    {P : Type}
    (l : Lattice P)
  where
    lo : l.Anchor
    hi : l.Anchor
  deriving DecidableEq

def
  Bracket.IsClamped
    {l : Lattice P}
    (b : l.Bracket)
  :
    Prop
  :=
    b.lo = b.hi

instance
  {l : Lattice P}
  (b : l.Bracket)
  :
    Decidable b.IsClamped
  :=
    inferInstanceAs (Decidable (_ = _))

/-- The anchors either side of `x`: the engine's `bracket`. Below the first anchor or above the
last it clamps there; otherwise `hi` is the first anchor at or past `x`. -/
def
  bracket
    (x : ℚ)
  :
    l.Bracket
  :=
    if x ≤ l.scalar l.first then ⟨l.first, l.first⟩
    else if l.scalar l.last ≤ x then ⟨l.last, l.last⟩
    else
      let hi := ((List.finRange l.pairs.length).find? (x ≤ l.scalar ·)).getD l.last
      ⟨⟨hi.val - 1, by omega⟩, hi⟩

end Lattice
end Nlhe
