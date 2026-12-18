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
    obtain ⟨v, hv⟩   := (relabeling o).map_surjective slot
    obtain ⟨w', hw'⟩ := (relabeling (p • o)).map_surjective slot
    obtain ⟨w, rfl⟩  := p.map_surjective w'
    refine ⟨v, w, hv, hw', ranksOf_eq_of_stat ?_⟩
    have place : position o v = position (p • o) (p.map w) := by
      rw [map_relabeling] at hv hw'
      simpa using congrArg Suit.toFin (hv.trans hw'.symm)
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
      obtain ⟨v, w, hv, hw, pocket, board⟩ := exists_slot_ranksOf p o slot
    · calc _ = (p • o).pocket.toHand.ranksOf (p.map w) := by
            rw [
              canonical,
              pocket_smul,
              Hole.toHand_smul,
              ← hw,
              part
            ]
        _ = o.pocket.toHand.ranksOf v := by rw [pocket_smul, Hole.toHand_smul, part, pocket]
        _ = _ := by rw [
          canonical,
          pocket_smul,
          Hole.toHand_smul,
          ← hv,
          part
        ]
    · calc _ = (p • o).board.ranksOf (p.map w) := by rw [canonical, board_smul, ← hw, part]
        _ = o.board.ranksOf v := by rw [board_smul, part, board]
        _ = _ := by rw [canonical, board_smul, ← hv, part]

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

/-- Already the representative: the engine's `Isomorphism::is_canonical`. -/
def
  isCanonical
    (o : Observation)
  :
    Bool
  :=
    relabeling o == 1

theorem
  position_lt_iff
    {o   : Observation}
    {t   : Suit}
    {u   : Suit}
  :
    position o t < position o u ↔ key o t < key o u
  :=
    by
    refine ⟨fun lt => ?_, position_lt_position⟩
    rcases lt_trichotomy (key o t) (key o u) with less | eq | more
    · exact less
    · exact absurd lt (by
        rw [key_injective o eq]
        exact lt_irrefl _)
    · exact absurd lt (position_lt_position more).asymm

private theorem
  card_below_slot
  :
    ∀ a : Suit, (Finset.univ.filter fun t : Suit => t.toFin < a.toFin).card = a.toFin
  :=
    by
    decide

theorem
  toFin_map_relabeling
    (o : Observation)
    (v : Suit)
  :
    ((relabeling o).map v).toFin = position o v
  :=
    by
    rw [map_relabeling, Suit.toFin_ofFin]

/-- A representative's keys rise with its suits. -/
theorem
  key_canonical_strictMono
    (o : Observation)
  :
    StrictMono (key (canonical o))
  :=
    by
    intro a b lt
    obtain ⟨v, rfl⟩ := (relabeling o).map_surjective a
    obtain ⟨w, rfl⟩ := (relabeling o).map_surjective b
    have ordered : position o v < position o w := by
      rw [← toFin_map_relabeling, ← toFin_map_relabeling]
      exact lt
    have := position_lt_iff.mp ordered
    unfold key at this ⊢
    rw [
      canonical,
      stat_smul,
      stat_smul,
      toFin_map_relabeling,
      toFin_map_relabeling
    ]
    have := (position o v).isLt
    have := (position o w).isLt
    have : (position o v : Nat) < position o w := ordered
    omega

/-- A representative sorts its own suits in place. -/
theorem
  relabeling_canonical
    (o : Observation)
  :
    relabeling (canonical o) = 1
  :=
    by
    refine Permutation.ext fun a => ?_
    rw [map_relabeling, Permutation.map_one]
    refine Suit.toFin_injective (Fin.ext ?_)
    rw [Suit.toFin_ofFin, val_position, ← card_below_slot a]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact (key_canonical_strictMono o).lt_iff_lt

theorem
  isCanonical_iff
    {o : Observation}
  :
    isCanonical o = true ↔ canonical o = o
  :=
    by
    rw [isCanonical, beq_iff_eq]
    constructor
    · intro is
      rw [canonical, is, one_smul]
    · intro fixed
      rw [← fixed, relabeling_canonical]

end Observation
end Nlhe
