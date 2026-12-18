import Nlhe.Cards.Hand.Min

namespace Nlhe

namespace Hand

/-- The lowest rank held: the engine's `hand.min_rank()`. -/
def
  minRank
    (h : Hand)
  :
    Option Rank
  :=
    h.min.map Card.rank

/-- The highest rank held: the engine's `hand.max_rank()`. -/
def
  maxRank
    (h : Hand)
  :
    Option Rank
  :=
    h.max.map Card.rank

theorem
  minRank_eq
    (h : Hand)
  :
    h.minRank = (h.toFinset.image Card.rank).min
  :=
    by
    unfold minRank
    cases eq : h.min with
    | none =>
      rw [min_eq_none.mp eq, toFinset_empty, Finset.image_empty]
      rfl
    | some c =>
      exact (min_eq_coe (Finset.mem_image_of_mem _ (mem_toFinset.mpr (min_mem eq))) fun r mem => by
        obtain ⟨d, held, rfl⟩ := Finset.mem_image.mp mem
        exact Card.rank_mono (min_le eq (mem_toFinset.mp held))).symm

theorem
  maxRank_eq
    (h : Hand)
  :
    h.maxRank = (h.toFinset.image Card.rank).max
  :=
    by
    unfold maxRank max
    cases eq : h.toFinset.max with
    | bot =>
      rw [Finset.max_eq_bot.mp eq, Finset.image_empty]
      rfl
    | coe c =>
      exact (max_eq_coe (Finset.mem_image_of_mem _ (Finset.mem_of_max eq)) fun r mem => by
        obtain ⟨d, held, rfl⟩ := Finset.mem_image.mp mem
        exact Card.rank_mono (Finset.le_max_of_eq held eq)).symm

end Hand
end Nlhe
