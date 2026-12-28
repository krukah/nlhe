import Nlhe.Cards.Observation
import Nlhe.Cards.Observation.Relabel
import Mathlib.GroupTheory.GroupAction.Defs
import Nlhe.Cards.Hand.RanksOf
import Nlhe.Cards.Observation.Key
import Nlhe.Cards.Observation.Position
import Nlhe.Cards.Observation.Below

namespace Nlhe

namespace Observation

/-! ### The canonical form -/

/-- The class representative: the engine's `Isomorphism::from(observation)`, unwrapped. -/
def
  canonical
    (o : Observation)
  :
    Observation
  :=
    relabeling o • o

/-- Each slot of the two representatives is filled from suits holding the same ranks. -/
theorem
  exists_slot_ranksOf
    (p    : Permutation)
    (o    : Observation)
    (slot : Suit)
  :
    ∃ v w,
      (relabeling o).map v = slot ∧
      (relabeling (p • o)).map (p.map w) = slot ∧
      o.pocket.toHand.ranksOf v = o.pocket.toHand.ranksOf w ∧
      o.board.ranksOf v = o.board.ranksOf w
  :=
    by
    obtain ⟨v, filled⟩ := (relabeling o).map_surjective slot
    obtain ⟨w', moved⟩ := (relabeling (p • o)).map_surjective slot
    obtain ⟨w, rfl⟩    := p.map_surjective w'
    refine ⟨v, w, filled, moved, ranksOf_eq_of_stat ?_⟩
    have place : position o v = position (p • o) (p.map w) := by
      rw [map_relabeling] at filled moved
      simpa using congrArg Suit.toFin (filled.trans moved.symm)
    have w₁ := below_le_position (p • o) (p.map w)
    have w₂ := position_lt_atMost (p • o) (p.map w)
    rw [stat_smul, below_smul] at w₁
    rw [stat_smul, atMost_smul] at w₂
    exact eq_of_place (below_le_position o v) (position_lt_atMost o v) (place ▸ w₁) (place ▸ w₂)

/-- Relabeling suits first does not change the representative. -/
theorem
  canonical_smul
    (p : Permutation)
    (o : Observation)
  :
    canonical (p • o) = canonical o
  :=
    by
    have part :
        ∀ (q : Permutation) (h : Hand) (u : Suit), (q.image h).ranksOf (q.map u) = h.ranksOf u :=
      Permutation.ranksOf_image
    refine ext (Hole.ext (Hand.eq_of_ranksOf fun slot => ?_)) (Hand.eq_of_ranksOf fun slot => ?_) <;>
      obtain ⟨v, w, filled, moved, pocket, board⟩ := exists_slot_ranksOf p o slot
    · calc _ = (p • o).pocket.toHand.ranksOf (p.map w) := by
            rw [
              canonical,
              pocket_smul,
              Hole.toHand_smul,
              ← moved,
              part
            ]
        _ = o.pocket.toHand.ranksOf v := by rw [pocket_smul, Hole.toHand_smul, part, pocket]
        _ = _ := by rw [
          canonical,
          pocket_smul,
          Hole.toHand_smul,
          ← filled,
          part
        ]
    · calc _ = (p • o).board.ranksOf (p.map w) := by rw [canonical, board_smul, ← moved, part]
        _ = o.board.ranksOf v := by rw [board_smul, part, board]
        _ = _ := by rw [canonical, board_smul, ← filled, part]

theorem
  canonical_canonical
    (o : Observation)
  :
    canonical (canonical o) = canonical o
  :=
    canonical_smul _ _

/-- Two observations share a representative exactly when a relabeling takes one to the other. -/
theorem
  canonical_eq_iff
    {a : Observation}
    {b : Observation}
  :
    canonical a = canonical b ↔ ∃ p : Permutation, p • a = b
  :=
    by
    constructor
    · intro same
      refine ⟨(relabeling b)⁻¹ * relabeling a, ?_⟩
      rw [
        mul_smul,
        ← canonical,
        same,
        canonical,
        inv_smul_smul
      ]
    · rintro ⟨p, rfl⟩
      exact (canonical_smul p a).symm

end Observation
end Nlhe
