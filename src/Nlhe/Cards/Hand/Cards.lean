import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Finset
import Nlhe.Cards.Hand.Ops
import Nlhe.Cards.Hand.Ops.ToFinset
import Nlhe.Cards.Hand.Ops.Contains
import Nlhe.Cards.Hand.Size
import Nlhe.Cards.Hand.Min
import Nlhe.Cards.Card.Parse

namespace Nlhe

namespace Hand

set_option maxRecDepth 8192 in

/-! ### Iteration, low to high -/

theorem
  size_remove_lt
    {h    : Hand}
    {c    : Card}
    (held : h.contains c = true)
  :
    (h.remove c).size < h.size
  :=
    by
    simp only [size, toFinset_remove]
    exact Finset.card_erase_lt_of_mem (mem_toFinset.mpr held)

/-- The cards low to high: the engine's `Vec<Card>::from(hand)`. -/
def
  cards
    (h : Hand)
  :
    List Card
  :=
    match _ : h.min with
    | none => []
    | some c => c :: (h.remove c).cards
termination_by h.size
decreasing_by exact size_remove_lt (min_mem ‹_›)

theorem
  mem_cards
    (h : Hand)
    (c : Card)
  :
    c ∈ h.cards ↔ h.contains c = true
  :=
    by
    induction h using cards.induct with
    | case1 h eq =>
      rw [cards, eq]
      simp only [List.not_mem_nil, false_iff, Bool.not_eq_true]
      rw [min_eq_none.mp eq, contains_empty]
    | case2 h d eq ih =>
      rw [
        cards,
        eq,
        List.mem_cons,
        ih,
        contains_remove
      ]
      by_cases same : d = c
      · subst same
        simp [min_mem eq]
      · simp [same, Ne.symm same]

theorem
  length_cards
    (h : Hand)
  :
    h.cards.length = h.size
  :=
    by
    induction h using cards.induct with
    | case1 h eq =>
      rw [cards, eq, min_eq_none.mp eq, size_empty]
      rfl
    | case2 h d eq ih =>
      rw [
        cards,
        eq,
        List.length_cons,
        ih,
        size,
        size,
        toFinset_remove,
        Finset.card_erase_of_mem (mem_toFinset.mpr (min_mem eq))
      ]
      have := Finset.card_pos.mpr ⟨d, mem_toFinset.mpr (min_mem eq)⟩
      omega

theorem
  toFinset_cards
    (h : Hand)
  :
    h.cards.toFinset = h.toFinset
  :=
    by
    ext c
    rw [List.mem_toFinset, mem_cards, mem_toFinset]

theorem
  nodup_cards
    (h : Hand)
  :
    h.cards.Nodup
  :=
    by
    rw [
      List.nodup_iff_le_length_dedup,
      ← List.card_toFinset,
      toFinset_cards,
      length_cards,
      size
    ]

def
  parse?
    (s : String)
  :
    Option Hand
  :=
    (Card.parseAll? s).map ofList

instance
  :
    Inhabited Hand
  :=
    ⟨empty⟩

instance
  :
    ToString Hand
  :=
    ⟨fun h => String.join (h.cards.map toString)⟩

instance
  :
    Repr Hand
  :=
    ⟨fun h _ => toString h⟩

end Hand
end Nlhe
