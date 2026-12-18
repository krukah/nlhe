import Nlhe.Cards.Observation

namespace Nlhe

namespace Observation

/-! ### Relabeling suits -/

theorem
  image_overlaps
    (p   : Permutation)
    (a   : Hand)
    (b   : Hand)
  :
    (p.image a).overlaps (p.image b) = a.overlaps b
  :=
    by
    apply Bool.eq_iff_iff.mpr
    rw [
      Hand.overlaps_iff,
      Hand.overlaps_iff,
      Permutation.toFinset_image,
      Permutation.toFinset_image,
      Finset.disjoint_image p.act_injective
    ]

/-- Relabels the suits of pocket and board alike: the engine's `permutation.permute(observation)`. -/
def
  permute
    (p : Permutation)
    (o : Observation)
  :
    Observation
  :=
    ⟨p • o.pocket, p.image o.board, by
      rw [Permutation.size_image]
      exact o.sizes,
      by
        rw [Hole.toHand_smul, image_overlaps]
        exact o.apart⟩

@[simp]
theorem
  pocket_permute
    (p : Permutation)
    (o : Observation)
  :
    (permute p o).pocket = p • o.pocket
  :=
    rfl

@[simp]
theorem
  board_permute
    (p : Permutation)
    (o : Observation)
  :
    (permute p o).board = p.image o.board
  :=
    rfl

/-- The relabelings act on observations. -/
instance
  :
    MulAction Permutation Observation
  where
    smul := permute
    one_smul _ := ext (one_smul _ _) (Permutation.image_one _)
    mul_smul _ _ _ := ext (mul_smul _ _ _) (Permutation.image_mul _ _ _)

theorem
  smul_def
    (p : Permutation)
    (o : Observation)
  :
    p • o = permute p o
  :=
    rfl

@[simp]
theorem
  pocket_smul
    (p : Permutation)
    (o : Observation)
  :
    (p • o).pocket = p • o.pocket
  :=
    rfl

@[simp]
theorem
  board_smul
    (p : Permutation)
    (o : Observation)
  :
    (p • o).board = p.image o.board
  :=
    rfl

end Observation
end Nlhe
