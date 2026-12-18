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

end Card
end Nlhe
