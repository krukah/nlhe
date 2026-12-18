import Nlhe.Cards.Observation
import Mathlib.GroupTheory.GroupAction.Defs
import Nlhe.Cards.Observation.Key
import Nlhe.Cards.Permutation.Equiv

namespace Nlhe

namespace Observation

/-- Where a suit lands in the sorted order: how many suits sort before it. -/
def
  position
    (o : Observation)
    (u : Suit)
  :
    Fin 4
  :=
    ⟨(Finset.univ.filter fun t => key o t < key o u).card, by
      have : (Finset.univ.filter fun t => key o t < key o u) ⊆ Finset.univ.erase u := fun t held => by
        simp only [Finset.mem_filter] at held
        exact Finset.mem_erase.mpr ⟨fun eq => (lt_irrefl _ (eq ▸ held.2)), Finset.mem_univ _⟩
      refine lt_of_le_of_lt (Finset.card_le_card this) ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Suit.card]
      decide⟩

theorem
  val_position
    (o : Observation)
    (u : Suit)
  :
    (position o u : Nat) = (Finset.univ.filter fun t => key o t < key o u).card
  :=
    rfl

theorem
  position_lt_position
    {o   : Observation}
    {t   : Suit}
    {u   : Suit}
    (lt  : key o t < key o u)
  :
    position o t < position o u
  :=
    by
    rw [Fin.lt_def, val_position, val_position]
    refine (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨t, ?_, ?_⟩))
    · intro x held
      simp only [Finset.mem_filter] at held ⊢
      exact ⟨held.1, held.2.trans lt⟩
    · simpa using lt
    · simp

theorem
  position_injective
    (o : Observation)
  :
    Function.Injective (position o)
  :=
    fun t u same => by
      rcases lt_trichotomy (key o t) (key o u) with lt | eq | gt
      · exact absurd same (position_lt_position lt).ne
      · exact key_injective o eq
      · exact absurd same (position_lt_position gt).ne'

private theorem
  sorting_injective
    (o : Observation)
  :
    Function.Injective fun u => Suit.ofFin (position o u)
  :=
    fun t u same => position_injective o (by simpa using congrArg Suit.toFin same)

/-- The relabeling that sorts the suits: the engine's `Permutation::from(&observation)`. -/
def
  relabeling
    (o : Observation)
  :
    Permutation
  :=
    (Permutation.ofImages? (Vector.ofFn fun i => Suit.ofFin (position o (Suit.ofFin i)))).get (by
      obtain ⟨p, found, -⟩ := Permutation.ofImages?_ofFn _ (sorting_injective o)
      rw [found]
      rfl)

theorem
  map_relabeling
    (o : Observation)
    (u : Suit)
  :
    (relabeling o).map u = Suit.ofFin (position o u)
  :=
    by
    obtain ⟨p, found, maps⟩ := Permutation.ofImages?_ofFn _ (sorting_injective o)
    simp only [relabeling, found, Option.get_some, maps]

end Observation
end Nlhe
