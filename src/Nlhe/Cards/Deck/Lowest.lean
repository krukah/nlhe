import Nlhe.Cards.Deck

namespace Nlhe

namespace Deck

/-- The `k` lowest cards left: a deterministic deal for walks that never read the cards. -/
def
  lowest
    (d : Deck)
    (k : Nat)
  :
    List Card
  :=
    d.toHand.cards.take k

private theorem
  size_lowest
    (d   : Deck)
    (two : 2 ≤ d.size)
  :
    (Hand.ofList (d.lowest 2)).size = 2
  :=
    by
    have nodup : (d.lowest 2).Nodup := (Hand.nodup_cards _).sublist (List.take_sublist _ _)
    rw [
      Hand.size,
      Hand.toFinset_ofList,
      List.toFinset_card_of_nodup nodup,
      lowest,
      List.length_take,
      Hand.length_cards
    ]
    exact min_eq_left two

/-- The two lowest cards left, as a hole, and the deck without them: a deterministic deal for walks
that never read the cards. -/
def
  lowestHole
    (d   : Deck)
    (two : 2 ≤ d.size)
  :
    Hole × Deck
  :=
    let hole := Hole.equivHand.symm ⟨_, d.size_lowest two⟩
    (hole, ofHand (d.toHand.inter hole.toHand.complement))

theorem
  size_lowestHole
    (d   : Deck)
    (two : 2 ≤ d.size)
  :
    (d.lowestHole two).2.size = d.size - 2
  :=
    by
    have sub : (Hand.ofList (d.lowest 2)).toFinset ⊆ d.toHand.toFinset := fun c held => by
      rw [Hand.toFinset_ofList, List.mem_toFinset] at held
      exact (Hand.mem_toFinset).mpr ((Hand.mem_cards _ _).mp (List.mem_of_mem_take held))
    have := d.size_lowest two
    simp only [
      lowestHole,
      size_eq,
      toHand_ofHand,
      Hand.size,
      Hand.toFinset_inter,
      Hand.toFinset_complement
    ] at this ⊢
    rw [← Finset.sdiff_eq_inter_compl, Finset.card_sdiff_of_subset (by exact sub)]
    change _ - (Hand.ofList (d.lowest 2)).toFinset.card = _
    rw [this]

end Deck
end Nlhe
