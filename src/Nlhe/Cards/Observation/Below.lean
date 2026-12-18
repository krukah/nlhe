import Nlhe.Cards.Observation
import Mathlib.GroupTheory.GroupAction.Defs
import Nlhe.Cards.Observation.Key
import Nlhe.Cards.Observation.Position

namespace Nlhe

namespace Observation

/-! ### The sorted stats are a class invariant -/

/-- How many suits have a stat below `a`. -/
def
  below
    (o : Observation)
    (a : Nat)
  :
    Nat
  :=
    (Finset.univ.filter fun t => stat o t < a).card

/-- How many suits have a stat of at most `a`. -/
def
  atMost
    (o : Observation)
    (a : Nat)
  :
    Nat
  :=
    (Finset.univ.filter fun t => stat o t ≤ a).card

theorem
  below_le_position
    (o : Observation)
    (u : Suit)
  :
    below o (stat o u) ≤ position o u
  :=
    by
    rw [val_position]
    refine Finset.card_le_card fun t held => ?_
    have lt := (Finset.mem_filter.mp held).2
    have := t.toFin.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold key
      omega⟩

/-- The suits keyed below `u` have stats at most `u`'s, and are not `u`. -/
private theorem
  filter_key_lt_subset
    (o : Observation)
    (u : Suit)
  :
    (Finset.univ.filter fun t => key o t < key o u)
      ⊆ (Finset.univ.filter fun t => stat o t ≤ stat o u).erase u
  :=
    by
    intro t held
    have lt := (Finset.mem_filter.mp held).2
    unfold key at lt
    have := u.toFin.isLt
    have := t.toFin.isLt
    refine Finset.mem_erase.mpr ⟨?_, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    rintro rfl
    omega

theorem
  position_lt_atMost
    (o : Observation)
    (u : Suit)
  :
    (position o u : Nat) < atMost o (stat o u)
  :=
    by
    have := Finset.card_le_card (filter_key_lt_subset o u)
    rw [Finset.card_erase_of_mem (by simp)] at this
    have : 0 < atMost o (stat o u) := Finset.card_pos.mpr ⟨u, by simp⟩
    rw [val_position]
    unfold atMost at *
    omega

theorem
  below_smul
    (p : Permutation)
    (o : Observation)
    (a : Nat)
  :
    below (p • o) a = below o a
  :=
    (Finset.card_equiv p.toPerm fun t => by simp [Permutation.toPerm, stat_smul]).symm

theorem
  atMost_smul
    (p : Permutation)
    (o : Observation)
    (a : Nat)
  :
    atMost (p • o) a = atMost o a
  :=
    (Finset.card_equiv p.toPerm fun t => by simp [Permutation.toPerm, stat_smul]).symm

/-- One stat sits at each place in the sorted order. -/
theorem
  eq_of_place
    {o     : Observation}
    {i     : Nat}
    {a     : Nat}
    {b     : Nat}
    (a₁    : below o a ≤ i)
    (a₂    : i < atMost o a)
    (b₁    : below o b ≤ i)
    (b₂    : i < atMost o b)
  :
    a = b
  :=
    by
    have order : ∀ {a b}, a < b → atMost o a ≤ below o b := fun lt =>
      Finset.card_le_card fun t held => by
        simp only [Finset.mem_filter] at held ⊢
        exact ⟨held.1, lt_of_le_of_lt held.2 lt⟩
    rcases lt_trichotomy a b with lt | eq | gt
    · exact absurd (order lt) (by omega)
    · exact eq
    · exact absurd (order gt) (by omega)

end Observation
end Nlhe
