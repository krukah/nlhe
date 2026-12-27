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
    low  : l.Anchor
    high : l.Anchor
  deriving DecidableEq

def
  Bracket.IsClamped
    {l : Lattice P}
    (b : l.Bracket)
  :
    Prop
  :=
    b.low = b.high

instance
  {l : Lattice P}
  (b : l.Bracket)
  :
    Decidable b.IsClamped
  :=
    inferInstanceAs (Decidable (_ = _))

/-- The anchors either side of `x`: the engine's `bracket`. Below the first anchor or above the
last it clamps there; otherwise `high` is the first anchor at or past `x`. -/
def
  bracket
    (x : ℚ)
  :
    l.Bracket
  :=
    if x ≤ l.scalar l.first then ⟨l.first, l.first⟩
    else if l.scalar l.last ≤ x then ⟨l.last, l.last⟩
    else
      let high := ((List.finRange l.pairs.length).find? (x ≤ l.scalar ·)).getD l.last
      ⟨⟨high.val - 1, by omega⟩, high⟩

end Lattice
end Nlhe
