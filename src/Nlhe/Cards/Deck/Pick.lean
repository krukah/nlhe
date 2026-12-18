import Nlhe.Cards.Deck

namespace Nlhe

namespace Deck

/-- Removes the `i`-th card left, counting from the lowest. -/
def
  pick
    (d : Deck)
    (i : Nat)
  :
    Option (Card × Deck)
  :=
    d.toHand.cards[i]?.map fun c => (c, ofHand (d.toHand.remove c))

theorem
  pick_some
    {d  : Deck}
    {i  : Nat}
    {c  : Card}
    {d' : Deck}
    (eq : d.pick i = some (c, d'))
  :
    d.toHand.contains c = true ∧ d'.toHand = d.toHand.remove c
  :=
    by
    simp only [pick, Option.map_eq_some_iff, Prod.mk.injEq] at eq
    obtain ⟨c', mem, rfl, rfl⟩ := eq
    exact ⟨(Hand.mem_cards _ _).mp (List.mem_of_getElem? mem), rfl⟩

end Deck
end Nlhe
