import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Bits
import Nlhe.Cards.Hand.Finset
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Of

namespace Nlhe

namespace Hand

/-! ### Moving a suit -/

private theorem
  testBit_suitWord
    (u : Suit)
    (j : Nat)
  :
    (suitWord u).toNat.testBit j = decide (j < 52 ∧ j % 4 = u.toFin.val)
  :=
    by
    by_cases lt : j < 52
    · have := suitWord_testBit ⟨j, lt⟩ u
      simp only at this
      rw [this]
      apply decide_eq_decide.mpr
      have := Card.suit_toFin (Card.ofIndex ⟨j, lt⟩)
      rw [Card.index_ofIndex] at this
      exact ⟨fun eq => ⟨lt, by rw [← this, eq]⟩, fun ⟨_, eq⟩ => Suit.toFin_injective (Fin.ext (by rw [this, eq]))⟩
    · rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (suitWord_small u) (Nat.pow_le_pow_right (by decide) (by omega)))]
      simp [lt]

/-- The cards of suit `u`, moved rank for rank to suit `t`, by one shift of the word: the engine's
`Permutation::shift`. -/
def
  moveSuit
    (h   : Hand)
    (u   : Suit)
    (t   : Suit)
  :
    Hand
  :=
    let y := h.bits &&& suitWord u
    ofBits (if u.toFin ≤ t.toFin then y <<< (t.toFin.val - u.toFin.val).toUInt64
      else y >>> (u.toFin.val - t.toFin.val).toUInt64)

theorem
  suit_eq_iff
    (c : Card)
    (t : Suit)
  :
    c.suit = t ↔ c.index.val % 4 = t.toFin.val
  :=
    by
    have ct := Card.suit_toFin c
    exact ⟨fun eq => by rw [← ct, eq], fun eq => Suit.toFin_injective (Fin.ext (by rw [ct, eq]))⟩

/-- Shifting suit `u` up to suit `t` moves each card to its rank in `t`. -/
private theorem
  testBit_shiftUp
    (h  : Hand)
    {u  : Suit}
    {t  : Suit}
    (c  : Card)
    (le : u.toFin ≤ t.toFin)
  :
    ((h.bits &&& suitWord u) <<< (t.toFin.val - u.toFin.val).toUInt64).toNat.testBit c.index.val =
      (decide (c.suit = t) && h.bits.toNat.testBit (4 * (c.index.val / 4) + u.toFin.val))
  :=
    by
    have ct := Card.suit_toFin c
    have st := u.toFin.isLt
    have tt := t.toFin.isLt
    have ci := c.index.isLt
    have same := suit_eq_iff c t
    rw [Fin.le_def] at le
    have k : (t.toFin.val - u.toFin.val).toUInt64.toNat = t.toFin.val - u.toFin.val := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [
      UInt64.toNat_shiftLeft,
      k,
      Nat.mod_eq_of_lt (by omega : t.toFin.val - u.toFin.val < 64),
      Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft,
      UInt64.toNat_and,
      Nat.testBit_and,
      testBit_suitWord
    ]
    by_cases on : c.index.val % 4 = t.toFin.val
    · have ge : c.index.val ≥ t.toFin.val - u.toFin.val := by omega
      have eq :
          c.index.val - (t.toFin.val - u.toFin.val)
            = 4 * (c.index.val / 4) + u.toFin.val := by omega
      have fits :
          4 * (c.index.val / 4) + u.toFin.val < 52 ∧
            (4 * (c.index.val / 4) + u.toFin.val) % 4 = u.toFin.val := by omega
      have small : c.index.val < 64 := by omega
      simp only [
        eq,
        decide_eq_true fits,
        decide_eq_true small,
        decide_eq_true ge,
        decide_eq_true (same.mpr on),
        Bool.true_and,
        Bool.and_true
      ]
    · rw [decide_eq_false (mt same.mp on), Bool.false_and]
      by_cases ge : c.index.val ≥ t.toFin.val - u.toFin.val
      · have off :
            ¬(c.index.val - (t.toFin.val - u.toFin.val) < 52 ∧
              (c.index.val - (t.toFin.val - u.toFin.val)) % 4 = u.toFin.val) := by omega
        simp only [decide_eq_false off, Bool.and_false]
      · simp only [decide_eq_false ge, Bool.false_and, Bool.and_false]

/-- Shifting suit `u` down to suit `t` moves each card to its rank in `t`. -/
private theorem
  testBit_shiftDown
    (h  : Hand)
    {u  : Suit}
    {t  : Suit}
    (c  : Card)
    (gt : ¬u.toFin ≤ t.toFin)
  :
    ((h.bits &&& suitWord u) >>> (u.toFin.val - t.toFin.val).toUInt64).toNat.testBit c.index.val =
      (decide (c.suit = t) && h.bits.toNat.testBit (4 * (c.index.val / 4) + u.toFin.val))
  :=
    by
    have ct := Card.suit_toFin c
    have st := u.toFin.isLt
    have tt := t.toFin.isLt
    have ci := c.index.isLt
    have same := suit_eq_iff c t
    rw [Fin.le_def] at gt
    have k : (u.toFin.val - t.toFin.val).toUInt64.toNat = u.toFin.val - t.toFin.val := by
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
    rw [
      UInt64.toNat_shiftRight,
      k,
      Nat.mod_eq_of_lt (by omega : u.toFin.val - t.toFin.val < 64),
      Nat.testBit_shiftRight,
      UInt64.toNat_and,
      Nat.testBit_and,
      testBit_suitWord
    ]
    by_cases on : c.index.val % 4 = t.toFin.val
    · have :
          u.toFin.val - t.toFin.val + c.index.val
            = 4 * (c.index.val / 4) + u.toFin.val := by omega
      have fits :
          4 * (c.index.val / 4) + u.toFin.val < 52 ∧
            (4 * (c.index.val / 4) + u.toFin.val) % 4 = u.toFin.val := by omega
      rw [this]
      simp only [decide_eq_true (same.mpr on), decide_eq_true fits]
      simp
    · have off :
          ¬(u.toFin.val - t.toFin.val + c.index.val < 52 ∧
            (u.toFin.val - t.toFin.val + c.index.val) % 4 = u.toFin.val) := by omega
      simp [decide_eq_false off, decide_eq_false (mt same.mp on)]


@[simp]
theorem
  contains_moveSuit
    (h   : Hand)
    (u   : Suit)
    (t   : Suit)
    (c   : Card)
  :
    (h.moveSuit u t).contains c = (decide (c.suit = t) && h.contains (Card.of c.rank u))
  :=
    by
    have index : (Card.of c.rank u).index.val = 4 * (c.index.val / 4) + u.toFin.val := by
      rw [Card.index_of, Card.rank_toFin]
    rw [moveSuit, contains_ofBits, contains_eq, index]
    split
    · exact testBit_shiftUp h c ‹_›
    · exact testBit_shiftDown h c ‹_›

/-- Every suit `u` moved to `f u`: the engine's `Permutation::image` when `f` is a relabeling. -/
def
  relabel
    (f : Suit → Suit)
    (h : Hand)
  :
    Hand
  :=
    ((h.moveSuit .c (f .c)).union (h.moveSuit .d (f .d))).union ((h.moveSuit .h (f .h)).union (h.moveSuit .s (f .s)))

theorem
  contains_relabel
    (f : Suit → Suit)
    (h : Hand)
    (c : Card)
  :
    (h.relabel f).contains c = decide (∃ u, f u = c.suit ∧ h.contains (Card.of c.rank u) = true)
  :=
    by
    apply Bool.eq_iff_iff.mpr
    simp only [
      relabel,
      contains_union,
      contains_moveSuit,
      Bool.or_eq_true,
      Bool.and_eq_true,
      decide_eq_true_eq
    ]
    constructor
    · rintro (((⟨eq, held⟩ | ⟨eq, held⟩) | (⟨eq, held⟩ | ⟨eq, held⟩)))
      exacts [⟨_, eq.symm, held⟩, ⟨_, eq.symm, held⟩, ⟨_, eq.symm, held⟩, ⟨_, eq.symm, held⟩]
    · rintro ⟨u, eq, held⟩
      cases u
      exacts [Or.inl (Or.inl ⟨eq.symm, held⟩), Or.inl (Or.inr ⟨eq.symm, held⟩), Or.inr (Or.inl ⟨eq.symm, held⟩),
        Or.inr (Or.inr ⟨eq.symm, held⟩)]

/-- Relabeling moves each card to its rank in the new suit. -/
theorem
  toFinset_relabel
    (f : Suit → Suit)
    (h : Hand)
  :
    (h.relabel f).toFinset = h.toFinset.image fun d => Card.of d.rank (f d.suit)
  :=
    by
    ext c
    simp only [mem_toFinset, contains_relabel, decide_eq_true_eq, Finset.mem_image]
    constructor
    · rintro ⟨u, eq, held⟩
      exact ⟨Card.of c.rank u, held, by rw [Card.rank_of, Card.suit_of, eq, Card.of_rank_suit]⟩
    · rintro ⟨d, held, rfl⟩
      exact ⟨d.suit, by rw [Card.suit_of], by
        rw [Card.rank_of, Card.of_rank_suit]
        exact held⟩

end Hand
end Nlhe
