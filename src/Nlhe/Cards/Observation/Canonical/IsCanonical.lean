import Nlhe.Cards.Observation.Canonical

namespace Nlhe

namespace Observation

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
