import Nlhe.Betting.Edge

namespace Nlhe

namespace Edge

/-- Edges are their shapes. -/
def
  equivShape
  :
    Edge ≃ Shape
  where
    toFun     := shape
    invFun    := ofShape
    left_inv  := ofShape_shape
    right_inv := shape_ofShape

theorem
  ext
    {a   : Edge}
    {b   : Edge}
    (h   : a.shape = b.shape)
  :
    a = b
  :=
    equivShape.injective h

noncomputable instance
  :
    Fintype Edge
  :=
    Fintype.ofEquiv _ equivShape.symm

theorem
  card
  :
    Fintype.card Edge = 19
  :=
    by
    rw [Fintype.card_congr equivShape]
    rfl

end Edge
end Nlhe
