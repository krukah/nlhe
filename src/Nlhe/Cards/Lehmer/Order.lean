import Nlhe.Cards.Lehmer
import Nlhe.Cards.Pick.Perm

namespace Nlhe

namespace Lehmer

/-- The orders of `k` cards: the codes below `k!`. -/
abbrev
  Order
    (k : Nat)
  :=
    {p : Lehmer // p.toNat < k.factorial}

/-- No reordering is an order of any size. -/
def
  Order.identity
    (k : Nat)
  :
    Order k
  :=
    ⟨Lehmer.identity, Nat.factorial_pos k⟩

theorem
  Order.lt_factorial
    {h : Hand}
    (p : Order h.size)
  :
    p.1.toNat < h.cards.length.factorial
  :=
    by
    rw [Hand.length_cards]
    exact p.2

theorem
  perm_arrange
    (h : Hand)
    (p : Order h.size)
  :
    (p.1.arrange h).Perm h.cards
  :=
    by
    have := perm_pick p.lt_factorial
    rwa [Hand.length_cards] at this

theorem
  of_arrange
    (h     : Hand)
    (small : h.size ≤ 5)
    (p     : Order h.size)
  :
    Lehmer.of (p.1.arrange h) = p.1
  :=
    by
    apply toNat_injective
    have len : (p.1.arrange h).length ≤ 5 := by
      rw [(perm_arrange h p).length_eq, Hand.length_cards]
      exact small
    rw [toNat, toNat_of len, arrange]
    have := code_pick (Hand.cards_sorted h) p.lt_factorial
    rwa [Hand.length_cards] at this

/-- A sequence of a hand's cards is that hand. -/
theorem
  ofList_eq_of_perm
    {h    : Hand}
    {l    : List Card}
    (perm : l.Perm h.cards)
  :
    Hand.ofList l = h
  :=
    Hand.toFinset_injective (by rw [Hand.toFinset_ofList, List.toFinset_eq_of_perm _ _ perm, Hand.toFinset_cards])

/-- The orders of a hand of at most five cards are its arrangements: an order is exactly a Lehmer
code. -/
def
  orders
    (h     : Hand)
    (small : h.size ≤ 5)
  :
    Order h.size ≃ {l : List Card // l.Perm h.cards}
  where
    toFun p := ⟨p.1.arrange h, perm_arrange h p⟩
    invFun l := ⟨Lehmer.of l.1, by
      have len : l.1.length = h.size := by rw [l.2.length_eq, Hand.length_cards]
      rw [toNat, toNat_of (by omega), ← len]
      exact code_lt _⟩
    left_inv p := Subtype.ext (of_arrange h small p)
    right_inv l := Subtype.ext (by
      have := arrange_of (l.2.nodup_iff.mpr (Hand.nodup_cards h)) (by
        rw [l.2.length_eq, Hand.length_cards]
        omega)
      rwa [ofList_eq_of_perm l.2] at this)

end Lehmer
end Nlhe
