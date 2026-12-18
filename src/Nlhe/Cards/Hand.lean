import Nlhe.Cards.Card
import Nlhe.Cards.Card.Of
import Nlhe.Cards.Bits
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.IntervalCases

namespace Nlhe

/-- An unordered set of cards, laid out as one machine word as in the engine: bit `Card.index`
is set exactly when the card is in the hand. The layout is private. Outside this file a hand is
its `toFinset` (`equivFinset : Hand ≃ Finset Card`), and every operation has a lemma saying what
it does to that set. -/
structure
  Hand
  where
    mk ::
    bits  : UInt64
    small : bits.toNat < 2 ^ 52

namespace Hand

/-! ### The word -/

/-- The word with only bit `i` set: the engine's `u64::from(card)`. -/
def
  bit
    (i : Fin 52)
  :
    UInt64
  :=
    1 <<< i.val.toUInt64

theorem
  bit_toNat
  :
    ∀ i : Fin 52, (bit i).toNat = 2 ^ i.val
  :=
    by
    decide

/-- All fifty-two bits: the engine's `Hand::mask()`. -/
def
  deck
  :
    UInt64
  :=
    0xFFFFFFFFFFFFF

theorem
  deck_toNat
  :
    deck.toNat = 2 ^ 52 - 1
  :=
    by
    decide

/-- Bits at or above fifty-two are clear. -/
theorem
  testBit_high
    (h    : Hand)
    {i    : Nat}
    (high : 52 ≤ i)
  :
    h.bits.toNat.testBit i = false
  :=
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le h.small (Nat.pow_le_pow_right (by decide) high))

/-- The engine's `hand.contains(&card)`: one AND against one bit. -/
def
  contains
    (h : Hand)
    (c : Card)
  :
    Bool
  :=
    h.bits &&& bit c.index != 0

theorem
  and_two_pow_eq_zero
    (x : Nat)
    (i : Nat)
  :
    x &&& 2 ^ i = 0 ↔ x.testBit i = false
  :=
    by
    constructor
    · intro zero
      simpa [Nat.testBit_and, Nat.testBit_two_pow] using congrArg (·.testBit i) zero
    · intro clear
      apply Nat.eq_of_testBit_eq
      intro j
      by_cases same : i = j
      · subst same
        simp [Nat.testBit_and, clear]
      · simp [Nat.testBit_and, same]

theorem
  contains_eq
    (h : Hand)
    (c : Card)
  :
    h.contains c = h.bits.toNat.testBit c.index.val
  :=
    by
    have := and_two_pow_eq_zero h.bits.toNat c.index.val
    cases hb : h.bits.toNat.testBit c.index.val <;>
      simp_all [contains, ← UInt64.toNat_inj, UInt64.toNat_and, bit_toNat]

/-- A hand is its cards: two hands holding the same cards are the same hand. -/
@[ext]
theorem
  ext
    {a    : Hand}
    {b    : Hand}
    (same : ∀ c, a.contains c = b.contains c)
  :
    a = b
  :=
    by
    have bits : a.bits = b.bits := by
      apply UInt64.toNat_inj.mp
      apply Nat.eq_of_testBit_eq
      intro i
      by_cases lt : i < 52
      · simpa [contains_eq, Card.index_ofIndex] using same (Card.ofIndex ⟨i, lt⟩)
      · rw [testBit_high a (Nat.le_of_not_lt lt), testBit_high b (Nat.le_of_not_lt lt)]
    cases a
    cases b
    simp_all

instance
  :
    DecidableEq Hand
  :=
    fun a b =>
      if same : a.bits = b.bits then isTrue (by
        cases a
        cases b
        simp_all) else isFalse fun eq => same (eq ▸ rfl)

/-- The engine's `Hand::from(u64)`: bits above the deck are dropped. -/
def
  ofBits
    (x : UInt64)
  :
    Hand
  :=
    ⟨x &&& deck, by
      rw [UInt64.toNat_and, deck_toNat, Nat.and_two_pow_sub_one_eq_mod]
      exact Nat.mod_lt _ (by decide)⟩

/-- The engine's `u64::from(hand)`. -/
def
  toBits
    (h : Hand)
  :
    UInt64
  :=
    h.bits

theorem
  toBits_lt
    (h : Hand)
  :
    h.toBits.toNat < 2 ^ 52
  :=
    h.small

theorem
  toBits_ofBits
    {x     : UInt64}
    (small : x.toNat < 2 ^ 52)
  :
    (ofBits x).toBits = x
  :=
    by
    apply UInt64.toNat_inj.mp
    rw [
      toBits,
      ofBits,
      UInt64.toNat_and,
      deck_toNat,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_eq_of_lt small
    ]

@[simp]
theorem
  ofBits_toBits
    (h : Hand)
  :
    ofBits h.toBits = h
  :=
    by
    obtain ⟨b, small⟩ := h
    simp only [ofBits, toBits, mk.injEq]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and, deck_toNat, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt small]

theorem
  contains_ofBits
    (x : UInt64)
    (c : Card)
  :
    (ofBits x).contains c = x.toNat.testBit c.index
  :=
    by
    rw [contains_eq]
    simp only [
      ofBits,
      UInt64.toNat_and,
      deck_toNat,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.testBit_mod_two_pow,
      decide_eq_true c.index.isLt,
      Bool.true_and
    ]

theorem
  contains_iff_testBit
    (h : Hand)
    (c : Card)
  :
    h.contains c = h.toBits.toNat.testBit c.index
  :=
    contains_eq h c

end Hand
end Nlhe
