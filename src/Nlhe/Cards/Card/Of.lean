import Nlhe.Cards.Card

namespace Nlhe

namespace Card

/-- The engine's `card.rank()`, the byte divided by four. -/
def
  rank
    (c : Card)
  :
    Rank
  :=
    Rank.ofFin ⟨c.index.val / 4, by
      have := c.index.isLt
      omega⟩

/-- The engine's `card.suit()`, the byte modulo four. -/
def
  suit
    (c : Card)
  :
    Suit
  :=
    Suit.ofFin ⟨c.index.val % 4, Nat.mod_lt _ (by decide)⟩

/-- The engine's `Card::from((rank, suit))`. -/
def
  of
    (r : Rank)
    (u : Suit)
  :
    Card
  :=
    ofIndex ⟨4 * r.toFin.val + u.toFin.val, by
      have := r.toFin.isLt
      have := u.toFin.isLt
      omega⟩

theorem
  index_of
    (r : Rank)
    (u : Suit)
  :
    (of r u).index.val = 4 * r.toFin.val + u.toFin.val
  :=
    by
    simp [of]

theorem
  index_val
    (c : Card)
  :
    c.index.val = 4 * c.rank.toFin.val + c.suit.toFin.val
  :=
    by
    simp only [rank, suit, Rank.toFin_ofFin, Suit.toFin_ofFin]
    omega

@[simp]
theorem
  rank_of
    (r : Rank)
    (u : Suit)
  :
    (of r u).rank = r
  :=
    by
    apply Rank.toFin_injective
    simp only [rank, Rank.toFin_ofFin, index_of]
    apply Fin.ext
    have := u.toFin.isLt
    simp only
    omega

@[simp]
theorem
  suit_of
    (r : Rank)
    (u : Suit)
  :
    (of r u).suit = u
  :=
    by
    apply Suit.toFin_injective
    simp only [suit, Suit.toFin_ofFin, index_of]
    apply Fin.ext
    have := u.toFin.isLt
    simp only
    omega

@[simp]
theorem
  of_rank_suit
    (c : Card)
  :
    of c.rank c.suit = c
  :=
    ext (Fin.ext (by rw [index_of, index_val]))

/-- A card is its rank and its suit. -/
def
  equivProd
  :
    Card ≃ Rank × Suit
  :=
    ⟨fun c => (c.rank, c.suit), fun p => of p.1 p.2, of_rank_suit, fun p => by simp⟩

theorem
  suit_toFin
    (c : Card)
  :
    c.suit.toFin.val = c.index.val % 4
  :=
    by
    simp [suit]

theorem
  rank_toFin
    (c : Card)
  :
    c.rank.toFin.val = c.index.val / 4
  :=
    by
    simp [rank]

/-- Ranks are the high bits of the index, so the order on cards refines the order on ranks. -/
theorem
  rank_mono
  :
    Monotone rank
  :=
    fun a b le => by
      rw [Rank.le_iff, Fin.le_def, rank_toFin, rank_toFin]
      exact Nat.div_le_div_right ((le_iff a b).mp le)

theorem
  eq_iff
    (a : Card)
    (b : Card)
  :
    a = b ↔ a.rank = b.rank ∧ a.suit = b.suit
  :=
    ⟨fun eq => eq ▸ ⟨rfl, rfl⟩, fun ⟨r, u⟩ => by rw [← of_rank_suit a, r, u, of_rank_suit]⟩

instance
  :
    Inhabited Card
  :=
    ⟨ofIndex 0⟩

instance
  :
    ToString Card
  :=
    ⟨fun c => s!"{c.rank}{c.suit}"⟩

instance
  :
    Repr Card
  :=
    ⟨fun c _ => toString c⟩

end Card
end Nlhe
