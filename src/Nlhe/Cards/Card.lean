import Nlhe.Cards.Rank
import Nlhe.Cards.Suit

namespace Nlhe

/-- A playing card, laid out as one byte as in the engine: the 52 cards are `0..52`, numbered
`4 * rank + suit`, so `2c = 0` and `As = 51`. The layout is private. Outside this file a card is
known by `index : Card ≃ Fin 52` (`equivFin`), or by its `rank` and `suit` (`equivProd`). -/
structure
  Card
  where
    private ofByte ::
    private byte : UInt8
    private lt   : byte.toNat < 52

namespace Card

/-- Position in a sorted deck, `2c = 0` through `As = 51`: the engine's `u8::from(card)`. -/
def
  index
    (c : Card)
  :
    Fin 52
  :=
    ⟨c.byte.toNat, c.lt⟩

/-- The engine's `Card::from(u8)`, total because the index is in range. -/
def
  ofIndex
    (i : Fin 52)
  :
    Card
  :=
    ⟨i.val.toUInt8, by
      rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) i.isLt⟩

@[simp]
theorem
  index_ofIndex
    (i : Fin 52)
  :
    (ofIndex i).index = i
  :=
    by
    apply Fin.ext
    change (i.val.toUInt8).toNat = i.val
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by
      have := i.isLt
      omega)

@[simp]
theorem
  ofIndex_index
    (c : Card)
  :
    ofIndex c.index = c
  :=
    by
    obtain ⟨b, lt⟩ := c
    simp only [ofIndex, index, ofByte.injEq]
    apply UInt8.toNat_inj.mp
    rw [Nat.toUInt8_eq, UInt8.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)

theorem
  index_injective
  :
    Function.Injective index
  :=
    fun a b same => by
      rw [← ofIndex_index a, same, ofIndex_index]

/-- Two cards with the same index are the same card. -/
@[ext]
theorem
  ext
    {a    : Card}
    {b    : Card}
    (same : a.index = b.index)
  :
    a = b
  :=
    index_injective same

/-- Cards are `Fin 52`. -/
def
  equivFin
  :
    Card ≃ Fin 52
  :=
    ⟨index, ofIndex, ofIndex_index, index_ofIndex⟩

instance
  :
    DecidableEq Card
  :=
    fun a b =>
      if same : a.byte = b.byte then isTrue (ext (Fin.ext (congrArg UInt8.toNat same)))
      else isFalse fun eq => same (eq ▸ rfl)

instance
  :
    Fintype Card
  :=
    Fintype.ofEquiv (Fin 52) equivFin.symm

@[simp]
theorem
  card
  :
    Fintype.card Card = 52
  :=
    by
    rw [Fintype.card_congr equivFin, Fintype.card_fin]

/-- Ordered by index, the engine's derived `Ord` on the byte. -/
instance
  :
    LinearOrder Card
  :=
    LinearOrder.lift' index index_injective

theorem
  le_iff
    (a : Card)
    (b : Card)
  :
    a ≤ b ↔ a.index ≤ b.index
  :=
    Iff.rfl

theorem
  lt_iff
    (a : Card)
    (b : Card)
  :
    a < b ↔ a.index < b.index
  :=
    Iff.rfl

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

/-- Reads `"As"`. -/
def
  parse?
  :
    List Char → Option Card
  | [r, s] => do pure (of (← Rank.parse? r) (← Suit.parse? s))
  | _ => none

/-- Reads concatenated cards, `"AsKh 2c"`, ignoring whitespace: the engine's `Card::parse`. -/
def
  parseAll?
    (s : String)
  :
    Option (List Card)
  :=
    go (s.toList.filter fun c => !c.isWhitespace)
where
  go : List Char → Option (List Card)
    | [] => some []
    | r :: s :: rest => do
      let card ← parse? [r, s]
      let tail ← go rest
      pure (card :: tail)
    | _ => none

end Card
end Nlhe
