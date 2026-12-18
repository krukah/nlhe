import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Cards
import Nlhe.Cards.Hand.Min
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Of
import Nlhe.Cards.Hand.Size
import Nlhe.Cards.Hand.Ops
import Nlhe.Cards.Hand.Ops.Contains
import Nlhe.Cards.Hand.Finset
import Mathlib.Data.List.Perm.Basic
import Nlhe.Cards.Pick
import Nlhe.Cards.Pick.Code

namespace Nlhe

/-- A hand's cards come out ascending. -/
theorem
  Hand.cards_sorted
    (h : Hand)
  :
    h.cards.Pairwise (· < ·)
  :=
    by
    induction h using Hand.cards.induct with
    | case1 h eq =>
      rw [Hand.cards, eq]
      exact List.Pairwise.nil
    | case2 h c eq ih =>
      rw [Hand.cards, eq, List.pairwise_cons]
      refine ⟨fun d held => ?_, ih⟩
      rw [Hand.mem_cards, Hand.contains_remove] at held
      simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at held
      exact lt_of_le_of_ne (Hand.min_le eq held.1) held.2

/-- The engine's `Lehmer(u8)`: the deal order of at most five cards, as the Lehmer code of the
sequence against its ascending order. -/
structure
  Lehmer
  where
    private ofByte ::
    private byte  : UInt8
    private small : byte.toNat < 120
  deriving DecidableEq

namespace Lehmer

/-- No reordering: ascending. -/
def
  identity
  :
    Lehmer
  :=
    ⟨0, by decide⟩

/-- The order of a sequence of at most five cards: the engine's `Lehmer::of`. -/
def
  «of»
    (cards : List Card)
  :
    Lehmer
  :=
    ⟨UInt8.ofNat (code cards % 120), by
      rw [
        UInt8.toNat_ofNat',
        Nat.mod_eq_of_lt (by
          have := Nat.mod_lt (code cards) (show 120 > 0 by decide)
          omega)
      ]
      exact Nat.mod_lt _ (by decide)⟩

/-- The code as its byte: the engine's `u8::from(lehmer)`. -/
def
  toUInt8
    (p : Lehmer)
  :
    UInt8
  :=
    p.byte

/-- A hand's cards in this order: the engine's `arrange`. -/
def
  arrange
    (p : Lehmer)
    (h : Hand)
  :
    List Card
  :=
    pick h.size h.cards p.byte.toNat

theorem
  toNat_of
    {cards : List Card}
    (short : cards.length ≤ 5)
  :
    (Lehmer.of cards).byte.toNat = code cards
  :=
    by
    have : code cards < 120 := Nat.lt_of_lt_of_le (code_lt cards) (Nat.factorial_le short)
    simp only [Lehmer.of, UInt8.toNat_ofNat']
    rw [Nat.mod_eq_of_lt this, Nat.mod_eq_of_lt (by omega)]

theorem
  perm_cards
    {cards : List Card}
    (nodup : cards.Nodup)
  :
    cards.Perm (Hand.ofList cards).cards
  :=
    (List.perm_ext_iff_of_nodup nodup (Hand.nodup_cards _)).mpr fun c => by simp [Hand.mem_cards]

/-- Arranging a sequence's cards by its order gives the sequence back. -/
theorem
  arrange_of
    {cards : List Card}
    (nodup : cards.Nodup)
    (short : cards.length ≤ 5)
  :
    (Lehmer.of cards).arrange (Hand.ofList cards) = cards
  :=
    by
    have perm := perm_cards nodup
    rw [arrange, toNat_of short, ← Hand.length_cards, ← perm.length_eq]
    exact pick_code (Hand.cards_sorted _) perm

/-- The code as a number. -/
def
  toNat
    (p : Lehmer)
  :
    Nat
  :=
    p.byte.toNat

theorem
  toNat_injective
  :
    Function.Injective toNat
  :=
    fun a b same => by
      obtain ⟨a, _⟩ := a
      obtain ⟨b, _⟩ := b
      simp only [toNat] at same
      simp only [ofByte.injEq]
      exact UInt8.toNat_inj.mp same

end Lehmer

end Nlhe
