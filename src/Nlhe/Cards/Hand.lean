import Nlhe.Cards.Card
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
    private mk ::
    private bits  : UInt64
    private small : bits.toNat < 2 ^ 52

namespace Hand

/-! ### The word -/

/-- The word with only bit `i` set: the engine's `u64::from(card)`. -/
private def
  bit
    (i : Fin 52)
  :
    UInt64
  :=
    1 <<< i.val.toUInt64

private theorem
  bit_toNat
  :
    ∀ i : Fin 52, (bit i).toNat = 2 ^ i.val
  :=
    by
    decide

/-- All fifty-two bits: the engine's `Hand::mask()`. -/
private def
  deck
  :
    UInt64
  :=
    0xFFFFFFFFFFFFF

private theorem
  deck_toNat
  :
    deck.toNat = 2 ^ 52 - 1
  :=
    by
    decide

/-- Bits at or above fifty-two are clear. -/
private theorem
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

private theorem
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

/-! ### The model -/

/-- The cards in the hand. -/
def
  toFinset
    (h : Hand)
  :
    Finset Card
  :=
    Finset.univ.filter fun c => h.contains c

@[simp]
theorem
  mem_toFinset
    {h : Hand}
    {c : Card}
  :
    c ∈ h.toFinset ↔ h.contains c = true
  :=
    by
    simp [toFinset]

theorem
  toFinset_injective
  :
    Function.Injective toFinset
  :=
    fun a b same =>
      ext fun c => Bool.eq_iff_iff.mpr (by rw [← mem_toFinset, ← mem_toFinset, same])

def
  empty
  :
    Hand
  :=
    ⟨0, by decide⟩

def
  ofCard
    (c : Card)
  :
    Hand
  :=
    ⟨bit c.index, by
      rw [bit_toNat]
      exact Nat.pow_lt_pow_right (by decide) c.index.isLt⟩

/-- Union: the engine's `Hand::or`, and its `+`. -/
def
  union
    (a : Hand)
    (b : Hand)
  :
    Hand
  :=
    ⟨a.bits ||| b.bits, by
      rw [UInt64.toNat_or]
      exact Nat.or_lt_two_pow a.small b.small⟩

@[simp]
theorem
  contains_empty
    (c : Card)
  :
    empty.contains c = false
  :=
    by
    simp [contains_eq, empty]

@[simp]
theorem
  contains_ofCard
    (c : Card)
    (d : Card)
  :
    (ofCard c).contains d = decide (c = d)
  :=
    by
    simp only [contains_eq, ofCard, bit_toNat, Nat.testBit_two_pow]
    by_cases same : c = d
    · simp [same]
    · have : c.index.val ≠ d.index.val := fun eq => same (Card.index_injective (Fin.ext eq))
      simp [same, this]

@[simp]
theorem
  contains_union
    (a   : Hand)
    (b   : Hand)
    (c   : Card)
  :
    (a.union b).contains c = (a.contains c || b.contains c)
  :=
    by
    simp [contains_eq, union]

/-- Collects cards: the engine's `FromIterator<Card>`. -/
def
  ofList
    (cards : List Card)
  :
    Hand
  :=
    cards.foldl (fun h c => h.union (ofCard c)) empty

@[simp]
theorem
  contains_ofList
    (cards : List Card)
    (c     : Card)
  :
    (ofList cards).contains c = decide (c ∈ cards)
  :=
    by
    suffices ∀ h : Hand,
        (cards.foldl (fun h c => h.union (ofCard c)) h).contains c = (h.contains c || decide (c ∈ cards)) by
      simpa [ofList] using this empty
    induction cards with
    | nil => simp
    | cons d rest ih =>
      intro h
      rw [List.foldl_cons, ih]
      by_cases same : c = d
      · subst same
        simp
      · simp [same, Ne.symm same]

def
  ofFinset
    (s : Finset Card)
  :
    Hand
  :=
    ofList ((List.finRange 52).map Card.ofIndex |>.filter (· ∈ s))

@[simp]
theorem
  contains_ofFinset
    (s : Finset Card)
    (c : Card)
  :
    (ofFinset s).contains c = decide (c ∈ s)
  :=
    by
    simp only [
      ofFinset,
      contains_ofList,
      List.mem_filter,
      List.mem_map,
      List.mem_finRange,
      true_and,
      decide_eq_true_eq
    ]
    exact decide_eq_decide.mpr
      ⟨fun ⟨_, mem⟩ => by simpa using mem, fun mem => ⟨⟨c.index, Card.ofIndex_index c⟩, by simpa using mem⟩⟩

/-- Hands are sets of cards. -/
def
  equivFinset
  :
    Hand ≃ Finset Card
  where
    toFun  := toFinset
    invFun := ofFinset
    left_inv h := ext fun c => by simp
    right_inv s := Finset.ext fun c => by simp

/-- For proofs only: there are 2^52 hands. -/
noncomputable instance
  :
    Fintype Hand
  :=
    Fintype.ofEquiv _ equivFinset.symm

@[simp]
theorem
  toFinset_empty
  :
    empty.toFinset = ∅
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_ofCard
    (c : Card)
  :
    (ofCard c).toFinset = {c}
  :=
    by
      ext
      simp [eq_comm]

@[simp]
theorem
  toFinset_union
    (a : Hand)
    (b : Hand)
  :
    (a.union b).toFinset = a.toFinset ∪ b.toFinset
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_ofList
    (cards : List Card)
  :
    (ofList cards).toFinset = cards.toFinset
  :=
    by
      ext
      simp

/-! ### Set operations, one instruction each -/

/-- Every card: the engine's `Hand::from(Hand::mask())`. -/
def
  full
  :
    Hand
  :=
    ⟨deck, by decide⟩

def
  inter
    (a : Hand)
    (b : Hand)
  :
    Hand
  :=
    ⟨a.bits &&& b.bits, by
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_left a.small⟩

/-- The engine's `hand.complement()`. -/
def
  complement
    (h : Hand)
  :
    Hand
  :=
    ⟨h.bits ^^^ deck, by
      rw [UInt64.toNat_xor, deck_toNat]
      exact Nat.xor_lt_two_pow h.small (by decide)⟩

/-- The engine's `hand.remove(card)`. -/
def
  remove
    (h : Hand)
    (c : Card)
  :
    Hand
  :=
    ⟨h.bits &&& (bit c.index ^^^ deck), by
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_left h.small⟩

/-- The engine's `Hand::overlaps`: some card is in both. -/
def
  overlaps
    (a : Hand)
    (b : Hand)
  :
    Bool
  :=
    a.bits &&& b.bits != 0

def
  subset
    (a : Hand)
    (b : Hand)
  :
    Bool
  :=
    a.bits &&& b.bits == a.bits

@[simp]
theorem
  contains_full
    (c : Card)
  :
    full.contains c = true
  :=
    by
    simp only [contains_eq, full, deck_toNat, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true c.index.isLt

@[simp]
theorem
  contains_inter
    (a   : Hand)
    (b   : Hand)
    (c   : Card)
  :
    (a.inter b).contains c = (a.contains c && b.contains c)
  :=
    by
    simp [contains_eq, inter]

@[simp]
theorem
  contains_complement
    (h : Hand)
    (c : Card)
  :
    h.complement.contains c = !h.contains c
  :=
    by
    have := c.index.isLt
    simp only [
      contains_eq,
      complement,
      UInt64.toNat_xor,
      deck_toNat,
      Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one,
      this,
      decide_true,
      Bool.xor_true
    ]

@[simp]
theorem
  contains_remove
    (h   : Hand)
    (c   : Card)
    (d   : Card)
  :
    (h.remove c).contains d = (h.contains d && !decide (c = d))
  :=
    by
    have lt := d.index.isLt
    have one := contains_ofCard c d
    simp only [contains_eq, ofCard, bit_toNat] at one
    simp only [
      contains_eq,
      remove,
      UInt64.toNat_and,
      UInt64.toNat_xor,
      bit_toNat,
      deck_toNat,
      Nat.testBit_and,
      Nat.testBit_xor,
      Nat.testBit_two_pow_sub_one,
      one,
      decide_eq_true lt,
      Bool.xor_true
    ]

@[simp]
theorem
  toFinset_full
  :
    full.toFinset = Finset.univ
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_inter
    (a : Hand)
    (b : Hand)
  :
    (a.inter b).toFinset = a.toFinset ∩ b.toFinset
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_complement
    (h : Hand)
  :
    h.complement.toFinset = h.toFinsetᶜ
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_remove
    (h : Hand)
    (c : Card)
  :
    (h.remove c).toFinset = h.toFinset.erase c
  :=
    by
    ext d
    by_cases same : c = d <;> simp [same, Ne.symm]

private theorem
  bits_eq_zero
    {h : Hand}
  :
    h.bits = 0 ↔ h = empty
  :=
    by
    constructor
    · intro zero
      cases h
      simp_all [empty]
    · intro eq
      subst eq
      rfl

theorem
  overlaps_toBits
    (a : Hand)
    (b : Hand)
  :
    a.overlaps b = (a.toBits &&& b.toBits != 0)
  :=
    rfl

theorem
  overlaps_iff
    (a : Hand)
    (b : Hand)
  :
    a.overlaps b = true ↔ ¬Disjoint a.toFinset b.toFinset
  :=
    by
    have : a.bits &&& b.bits = (a.inter b).bits := rfl
    rw [
      overlaps,
      bne_iff_ne,
      ne_eq,
      this,
      bits_eq_zero,
      ← toFinset_injective.eq_iff,
      toFinset_inter,
      toFinset_empty,
      Finset.disjoint_iff_inter_eq_empty
    ]

theorem
  subset_iff
    (a : Hand)
    (b : Hand)
  :
    a.subset b = true ↔ a.toFinset ⊆ b.toFinset
  :=
    by
    have : a.bits &&& b.bits = (a.inter b).bits := rfl
    have same : a.subset b = true ↔ a.inter b = a := by
      rw [subset, beq_iff_eq, this]
      exact ⟨fun eq => by
        cases a
        simp_all [inter], fun eq => congrArg bits eq⟩
    rw [same, ← toFinset_injective.eq_iff, toFinset_inter, Finset.inter_eq_left]

/-! ### Size, by a table of byte counts -/

private theorem
  ones_shift
    (a : Nat)
    (b : Nat)
    (n : Nat)
  :
    Bits.ones (a + b) n = Bits.ones a n + Bits.ones b (n >>> a)
  :=
    by
    simp [Bits.ones, Finset.sum_range_add, Nat.testBit_shiftRight]

private theorem
  ones_mod
    (w : Nat)
    (n : Nat)
  :
    Bits.ones w (n % 2 ^ w) = Bits.ones w n
  :=
    Finset.sum_congr rfl fun i mem => by
      rw [Nat.testBit_mod_two_pow, decide_eq_true (Finset.mem_range.mp mem), Bool.true_and]

/-- Set bits of each byte. -/
private def
  byteCounts
  :
    Array Nat
  :=
    Array.ofFn (n := 256) fun b => Bits.ones 8 b

private def
  countByte
    (x : UInt64)
  :
    Nat
  :=
    byteCounts[(x &&& 255).toNat]'(by
      rw [UInt64.toNat_and, byteCounts, Array.size_ofFn]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide))

private theorem
  countByte_eq
    (x : UInt64)
  :
    countByte x = Bits.ones 8 x.toNat
  :=
    by
    have : (255 : UInt64).toNat = 2 ^ 8 - 1 := rfl
    simp only [countByte, byteCounts, Array.getElem_ofFn]
    rw [UInt64.toNat_and, this, Nat.and_two_pow_sub_one_eq_mod, ones_mod]

/-- The number of cards: the engine's `hand.size()`. -/
def
  size
    (h : Hand)
  :
    Nat
  :=
    h.toFinset.card

/-- Seven byte lookups cover the fifty-two bits. -/
private def
  sizeBits
    (h : Hand)
  :
    Nat
  :=
    countByte h.bits + countByte (h.bits >>> 8) + countByte (h.bits >>> 16) + countByte (h.bits >>> 24) +
      countByte (h.bits >>> 32) + countByte (h.bits >>> 40) + countByte (h.bits >>> 48)

/-- The number of cards is the number of set bits. -/
theorem
  size_eq_ones
    (h : Hand)
  :
    h.size = Bits.ones 52 h.toBits.toNat
  :=
    by
    rw [
      toBits,
      size,
      toFinset,
      Finset.card_filter,
      ← Card.equivFin.symm.sum_comp,
      Bits.ones,
      ← Fin.sum_univ_eq_sum_range
    ]
    refine Finset.sum_congr rfl fun i _ => ?_
    change (if h.contains (Card.ofIndex i) = true then 1 else 0) = _
    rw [contains_eq, Card.index_ofIndex]
    cases h.bits.toNat.testBit i <;> rfl

@[csimp]
theorem
  size_eq_sizeBits
  :
    @size = @sizeBits
  :=
    by
    funext h
    have high : Bits.ones 4 (h.bits.toNat >>> 52) = 0 := by
      simp [Bits.ones, Nat.testBit_shiftRight, testBit_high h (Nat.le_add_right 52 _)]
    have split := ones_shift 52 4 h.bits.toNat
    simp only [high, Nat.add_zero] at split
    rw [size_eq_ones, toBits, ← split, sizeBits]
    simp only [countByte_eq, UInt64.toNat_shiftRight]
    rw [
      show (52 + 4 : Nat) = 8 + 48 from rfl,
      ones_shift,
      show (48 : Nat) = 8 + 40 from rfl,
      ones_shift,
      show (40 : Nat) = 8 + 32 from rfl,
      ones_shift,
      show (32 : Nat) = 8 + 24 from rfl,
      ones_shift,
      show (24 : Nat) = 8 + 16 from rfl,
      ones_shift,
      show (16 : Nat) = 8 + 8 from rfl,
      ones_shift
    ]
    simp only [← Nat.shiftRight_add, Nat.add_assoc]
    rfl

@[simp]
theorem
  size_empty
  :
    empty.size = 0
  :=
    by
    simp [size]

@[simp]
theorem
  size_full
  :
    full.size = 52
  :=
    by
    simp [size]

theorem
  size_complement
    (h : Hand)
  :
    h.complement.size = 52 - h.size
  :=
    by
    simp [size, Finset.card_compl]

/-! ### Suits and ranks -/

private def
  suitWord
  :
    Suit → UInt64
  | .c => 0x1111111111111 | .d => 0x2222222222222 | .h => 0x4444444444444 | .s => 0x8888888888888

private theorem
  suitWord_small
  :
    ∀ u, (suitWord u).toNat < 2 ^ 52
  :=
    by
    decide

private theorem
  suitWord_testBit
  :
    ∀ i : Fin 52, ∀ u, (suitWord u).toNat.testBit i = decide ((Card.ofIndex i).suit = u)
  :=
    by
    decide

/-- The thirteen cards of a suit: the engine's `u64::from(suit)`. -/
def
  ofSuit
    (u : Suit)
  :
    Hand
  :=
    ⟨suitWord u, suitWord_small u⟩

private def
  rankWord
    (r : Rank)
  :
    UInt64
  :=
    0xF <<< (4 * r.toFin.val).toUInt64

private theorem
  rankWord_small
  :
    ∀ r, (rankWord r).toNat < 2 ^ 52
  :=
    by
    decide

private theorem
  rankWord_testBit
  :
    ∀ i : Fin 52, ∀ r, (rankWord r).toNat.testBit i = decide ((Card.ofIndex i).rank = r)
  :=
    by
    decide

/-- The four cards of a rank: the engine's `u64::from(rank)`. -/
def
  ofRank
    (r : Rank)
  :
    Hand
  :=
    ⟨rankWord r, rankWord_small r⟩

@[simp]
theorem
  contains_ofSuit
    (u : Suit)
    (c : Card)
  :
    (ofSuit u).contains c = decide (c.suit = u)
  :=
    by
    simpa [contains_eq, ofSuit] using suitWord_testBit c.index u

@[simp]
theorem
  contains_ofRank
    (r : Rank)
    (c : Card)
  :
    (ofRank r).contains c = decide (c.rank = r)
  :=
    by
    simpa [contains_eq, ofRank] using rankWord_testBit c.index r

@[simp]
theorem
  toFinset_ofSuit
    (u : Suit)
  :
    (ofSuit u).toFinset = Finset.univ.filter (·.suit = u)
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_ofRank
    (r : Rank)
  :
    (ofRank r).toFinset = Finset.univ.filter (·.rank = r)
  :=
    by
      ext
      simp

/-- The cards of one suit: the engine's `hand.of(&suit)`. -/
def
  «of»
    (h : Hand)
    (u : Suit)
  :
    Hand
  :=
    h.inter (ofSuit u)

@[simp]
theorem
  toFinset_of
    (h : Hand)
    (u : Suit)
  :
    (h.of u).toFinset = h.toFinset.filter (·.suit = u)
  :=
    by
    ext
    simp [«of»]

/-- How many cards of one rank. -/
def
  count
    (h : Hand)
    (r : Rank)
  :
    Nat
  :=
    (h.inter (ofRank r)).size

theorem
  count_eq
    (h : Hand)
    (r : Rank)
  :
    h.count r = (h.toFinset.filter (·.rank = r)).card
  :=
    by
    simp only [
      count,
      size,
      toFinset_inter,
      toFinset_ofRank,
      Finset.inter_filter,
      Finset.inter_univ
    ]

/-- Set bits of each nibble, packed four bits apiece into one word. -/
private def
  countNibble
    (x : UInt64)
  :
    Nat
  :=
    ((0x4332322132212110 : UInt64) >>> ((x &&& 15) <<< 2) &&& 15).toNat

private theorem
  countNibble_eq
    (x : UInt64)
  :
    countNibble x = Bits.ones 4 x.toNat
  :=
    by
    have table : ∀ n : Fin 16, countNibble n.val.toUInt64 = Bits.ones 4 n.val := by
      simp only [Bits.ones, Finset.sum_range_succ, Finset.sum_range_zero]
      decide
    have low : (x &&& 15).toNat < 16 := by
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    have same : countNibble x = countNibble (x &&& 15) := by simp [countNibble, UInt64.and_assoc]
    have mod : (x &&& 15).toNat = x.toNat % 2 ^ 4 := by
      rw [UInt64.toNat_and, show (15 : UInt64).toNat = 2 ^ 4 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
    rw [same, ← ones_mod, ← mod, ← table ⟨_, low⟩]
    simp

/-- One nibble holds a rank's four cards. -/
private def
  countBits
    (h : Hand)
    (r : Rank)
  :
    Nat
  :=
    countNibble (h.bits >>> (4 * r.toFin.val).toUInt64)

@[csimp]
theorem
  count_eq_countBits
  :
    @count = @countBits
  :=
    by
    funext h r
    have shift : ((4 * r.toFin.val).toUInt64.toNat % 64) = 4 * r.toFin.val := by
      have := r.toFin.isLt
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    have cards :
        h.toFinset.filter (·.rank = r)
          = (Finset.univ.filter fun u : Suit => h.contains (Card.of r u)).image (Card.of r) := by
      ext c
      simp only [
        Finset.mem_filter,
        mem_toFinset,
        Finset.mem_image,
        Finset.mem_univ,
        true_and
      ]
      constructor
      · rintro ⟨held, rfl⟩
        exact ⟨c.suit, by rwa [Card.of_rank_suit], Card.of_rank_suit c⟩
      · rintro ⟨u, held, rfl⟩
        exact ⟨held, Card.rank_of _ _⟩
    rw [
      count_eq,
      countBits,
      countNibble_eq,
      UInt64.toNat_shiftRight,
      shift,
      cards,
      Finset.card_image_of_injective _ fun a b same => by simpa using congrArg Card.suit same,
      Finset.card_filter,
      ← Suit.equivFin.symm.sum_comp,
      Fin.sum_univ_four
    ]
    simp only [
      Bits.ones,
      Finset.sum_range_succ,
      Finset.sum_range_zero,
      Nat.testBit_shiftRight,
      contains_eq,
      Card.index_of
    ]
    have ends : ∀ i : Fin 4, (Suit.equivFin.symm i).toFin = i := Suit.toFin_ofFin
    simp only [ends]
    cases h.bits.toNat.testBit (4 * r.toFin.val + 0) <;> cases h.bits.toNat.testBit (4 * r.toFin.val + 1) <;>
      cases h.bits.toNat.testBit (4 * r.toFin.val + 2) <;> cases h.bits.toNat.testBit (4 * r.toFin.val + 3) <;> rfl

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
    have ct := Card.suit_toFin c
    have st := u.toFin.isLt
    have tt := t.toFin.isLt
    have ci := c.index.isLt
    have index : (Card.of c.rank u).index.val = 4 * (c.index.val / 4) + u.toFin.val := by
      rw [Card.index_of, Card.rank_toFin]
    have same : c.suit = t ↔ c.index.val % 4 = t.toFin.val :=
      ⟨fun eq => by rw [← ct, eq], fun eq => Suit.toFin_injective (Fin.ext (by rw [ct, eq]))⟩
    rw [moveSuit, contains_ofBits, contains_eq, index]
    split
    · next le =>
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
    · next gt =>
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

/-! ### Ranks present -/

/-- The engine's bit trick: fold each four-bit rank group onto its low bit, then gather the
thirteen low bits into a 13-bit mask. -/
private def
  ranksWord
    (x : UInt64)
  :
    UInt64
  :=
    let x := x ||| (x >>> 1)
    let x := x ||| (x >>> 2)
    let x := x &&& (0x1111111111111 : UInt64)
    (x &&& (0x1 : UInt64)) ||| ((x >>> 3) &&& (0x2 : UInt64)) ||| ((x >>> 6) &&& (0x4 : UInt64)) |||
      ((x >>> 9) &&& (0x8 : UInt64)) ||| ((x >>> 12) &&& (0x10 : UInt64)) ||| ((x >>> 15) &&& (0x20 : UInt64)) |||
      ((x >>> 18) &&& (0x40 : UInt64)) ||| ((x >>> 21) &&& (0x80 : UInt64)) ||| ((x >>> 24) &&& (0x100 : UInt64)) |||
      ((x >>> 27) &&& (0x200 : UInt64)) ||| ((x >>> 30) &&& (0x400 : UInt64)) ||| ((x >>> 33) &&& (0x800 : UInt64)) |||
      ((x >>> 36) &&& (0x1000 : UInt64))

private theorem
  ranksWord_testBit
    (x : UInt64)
  :
    ∀ k : Fin 13, (ranksWord x).toNat.testBit k =
      (x.toNat.testBit (4 * k) || x.toNat.testBit (4 * k + 1) || x.toNat.testBit (4 * k + 2) ||
        x.toNat.testBit (4 * k + 3))
  :=
    by
    intro ⟨k, lt⟩
    simp only [
      ranksWord,
      UInt64.toNat_or,
      UInt64.toNat_and,
      UInt64.toNat_shiftRight,
      Nat.testBit_or,
      Nat.testBit_and,
      Nat.testBit_shiftRight,
      UInt64.reduceToNat,
      Nat.reduceMod
    ]
    interval_cases k <;> simp [Nat.testBit, Bool.or_assoc]

private theorem
  ranksWord_lt
    (x : UInt64)
  :
    (ranksWord x).toNat < 2 ^ 13
  :=
    by
    have term : ∀ y c : UInt64, c.toNat < 2 ^ 13 → (y &&& c).toNat < 2 ^ 13 := fun y c lt => by
      rw [UInt64.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right lt
    simp only [ranksWord, UInt64.toNat_or]
    repeat' apply Nat.or_lt_two_pow
    all_goals (
      apply term
      decide)

/-- Suits collapsed away: the engine's `hand.ranks()`, with bit `r` set exactly when the hand
holds a card of rank `r`. -/
def
  ranks
    (h : Hand)
  :
    UInt16
  :=
    (ranksWord h.bits).toUInt16

theorem
  ranks_lt
    (h : Hand)
  :
    h.ranks.toNat < 2 ^ 13
  :=
    by
    rw [ranks, UInt64.toNat_toUInt16, Nat.mod_eq_of_lt (Nat.lt_trans (ranksWord_lt _) (by decide))]
    exact ranksWord_lt _

private theorem
  exists_rank
    (h : Hand)
    (r : Rank)
  :
    (∃ c ∈ h.toFinset, c.rank = r) ↔
      ∃ u : Suit, h.bits.toNat.testBit (4 * r.toFin.val + u.toFin.val) = true
  :=
    by
    constructor
    · rintro ⟨c, mem, rfl⟩
      exact ⟨c.suit, by
        rw [mem_toFinset, contains_eq, Card.index_val] at mem
        exact mem⟩
    · rintro ⟨u, set⟩
      exact ⟨Card.of r u, by
        rw [mem_toFinset, contains_eq, Card.index_of]
        exact set, Card.rank_of r u⟩

theorem
  testBit_ranks
    (h : Hand)
    (r : Rank)
  :
    h.ranks.toNat.testBit r.toFin = decide (∃ c ∈ h.toFinset, c.rank = r)
  :=
    by
    rw [ranks, UInt64.toNat_toUInt16, Nat.mod_eq_of_lt (Nat.lt_trans (ranksWord_lt _) (by decide)), ranksWord_testBit]
    apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, exists_rank]
    simp only [Bool.or_eq_true]
    constructor
    · rintro (((set | set) | set) | set)
      exacts [⟨.c, set⟩, ⟨.d, set⟩, ⟨.h, set⟩, ⟨.s, set⟩]
    · rintro ⟨u, set⟩
      cases u
      exacts [Or.inl (Or.inl (Or.inl set)), Or.inl (Or.inl (Or.inr set)), Or.inl (Or.inr set), Or.inr set]

/-! ### Ranks by multiplicity -/

/-- In each rank's nibble, the low bit says whether at least `n` of its four cards are held. -/
private def
  nibbleAtLeast
    (x : UInt64)
  :
    Nat → UInt64
  | 0 => 0x1111111111111
  | 1 => x ||| x >>> 1 ||| x >>> 2 ||| x >>> 3
  | 2 => x &&& x >>> 1 ||| x &&& x >>> 2 ||| x &&& x >>> 3 ||| x >>> 1 &&& x >>> 2 ||| x >>> 1 &&& x >>> 3 |||
      x >>> 2 &&& x >>> 3
  | 3 => x &&& x >>> 1 &&& x >>> 2 ||| x &&& x >>> 1 &&& x >>> 3 ||| x &&& x >>> 2 &&& x >>> 3 |||
      x >>> 1 &&& x >>> 2 &&& x >>> 3
  | 4 => x &&& x >>> 1 &&& x >>> 2 &&& x >>> 3
  | _ => 0

/-- The ranks held at least `n` times, as a 13-bit mask: the engine's rank-count masks. -/
@[inline]
def
  atLeast
    (h : Hand)
    (n : Nat)
  :
    UInt16
  :=
    (ranksWord (nibbleAtLeast h.bits n &&& 0x1111111111111)).toUInt16

private theorem
  count_bits
    (h : Hand)
    (r : Rank)
  :
    h.count r =
      (h.bits.toNat.testBit (4 * r.toFin.val)).toNat + (h.bits.toNat.testBit (4 * r.toFin.val + 1)).toNat +
        (h.bits.toNat.testBit (4 * r.toFin.val + 2)).toNat + (h.bits.toNat.testBit (4 * r.toFin.val + 3)).toNat
  :=
    by
    have shift : ((4 * r.toFin.val).toUInt64.toNat % 64) = 4 * r.toFin.val := by
      have := r.toFin.isLt
      rw [Nat.toUInt64_eq, UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
    rw [
      congrFun (congrFun count_eq_countBits h) r,
      countBits,
      countNibble_eq,
      UInt64.toNat_shiftRight,
      shift
    ]
    simp only [
      Bits.ones,
      Finset.sum_range_succ,
      Finset.sum_range_zero,
      Nat.testBit_shiftRight,
      Nat.zero_add,
      Nat.add_zero
    ]

theorem
  atLeast_lt
    (h : Hand)
    (n : Nat)
  :
    (h.atLeast n).toNat < 2 ^ 13
  :=
    by
    rw [atLeast, UInt64.toNat_toUInt16, Nat.mod_eq_of_lt (Nat.lt_trans (ranksWord_lt _) (by decide))]
    exact ranksWord_lt _

private theorem
  testBit_nibbles
  :
    ∀ i : Fin 64,
      (0x1111111111111 : UInt64).toNat.testBit i = decide (i.val < 52 ∧ i.val % 4 = 0)
  :=
    by
    decide

/-- Bit `r` of `atLeast h n` is set exactly when the hand holds at least `n` cards of rank `r`. -/
theorem
  testBit_atLeast
    (h : Hand)
    (n : Nat)
    (r : Rank)
  :
    (h.atLeast n).toNat.testBit r.toFin = decide (n ≤ h.count r)
  :=
    by
    rw [
      atLeast,
      UInt64.toNat_toUInt16,
      Nat.mod_eq_of_lt (Nat.lt_trans (ranksWord_lt _) (by decide)),
      ranksWord_testBit,
      count_bits
    ]
    have lt := r.toFin.isLt
    generalize r.toFin.val = k at lt ⊢
    have nib :
        ∀ i, i < 4 → (0x1111111111111 : UInt64).toNat.testBit (4 * k + i) = decide (i = 0) := fun i small => by
      rw [testBit_nibbles ⟨4 * k + i, by omega⟩]
      exact decide_eq_decide.mpr (show 4 * k + i < 52 ∧ (4 * k + i) % 4 = 0 ↔ i = 0 by omega)
    have nib0 := nib 0 (by decide)
    rw [Nat.add_zero] at nib0
    simp only [
      UInt64.toNat_and,
      Nat.testBit_and,
      nib0,
      nib 1 (by decide),
      nib 2 (by decide),
      nib 3 (by decide)
    ]
    simp only [
      decide_true,
      Bool.and_true,
      Bool.and_false,
      Bool.or_false,
      show decide ((1 : Nat) = 0) = false from rfl,
      show decide ((2 : Nat) = 0) = false from rfl,
      show decide ((3 : Nat) = 0) = false from rfl
    ]
    rcases n with _ | _ | _ | _ | _ | n
    · rw [nibbleAtLeast, nib0]
      simp
    all_goals simp only [
      nibbleAtLeast,
      UInt64.toNat_or,
      UInt64.toNat_and,
      UInt64.toNat_shiftRight,
      Nat.testBit_or,
      Nat.testBit_and,
      Nat.testBit_shiftRight,
      UInt64.reduceToNat,
      Nat.reduceMod,
      Nat.zero_testBit
    ]
    all_goals
      try simp only [Nat.add_comm 1 (4 * k), Nat.add_comm 2 (4 * k), Nat.add_comm 3 (4 * k)]
      cases h.bits.toNat.testBit (4 * k) <;> cases h.bits.toNat.testBit (4 * k + 1) <;>
        cases h.bits.toNat.testBit (4 * k + 2) <;> cases h.bits.toNat.testBit (4 * k + 3) <;> simp

/-! ### Lowest and highest card -/

private theorem
  min_eq_coe
    {α     : Type}
    [LinearOrder α]
    {s     : Finset α}
    {a     : α}
    (mem   : a ∈ s)
    (least : ∀ b ∈ s, a ≤ b)
  :
    s.min = a
  :=
    le_antisymm (Finset.min_le mem) (Finset.le_min fun b mem => WithTop.coe_le_coe.mpr (least b mem))

private theorem
  max_eq_coe
    {α    : Type}
    [LinearOrder α]
    {s    : Finset α}
    {a    : α}
    (mem  : a ∈ s)
    (most : ∀ b ∈ s, b ≤ a)
  :
    s.max = a
  :=
    le_antisymm (Finset.max_le fun b mem => WithBot.coe_le_coe.mpr (most b mem)) (Finset.le_max mem)

/-- Position of the lowest set bit of a byte, eight for none. -/
private def
  lowBit8
    (b : Nat)
  :
    Nat
  :=
    ((List.range 8).find? b.testBit).getD 8

set_option maxRecDepth 8192 in
private theorem
  lowBit8_spec
  :
    ∀ b : Fin 256,
      (∀ j : Fin 8, j.val < lowBit8 b → b.val.testBit j = false) ∧
        (b.val ≠ 0 → b.val.testBit (lowBit8 b) = true)
  :=
    by
    decide

private def
  lowBits
  :
    Array Nat
  :=
    Array.ofFn (n := 256) fun b => lowBit8 b

private theorem
  lowBits_size
  :
    lowBits.size = 256
  :=
    Array.size_ofFn

private theorem
  byte_lt
    (x : UInt64)
  :
    (x &&& 255).toNat < lowBits.size
  :=
    by
    rw [UInt64.toNat_and, lowBits_size]
    exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)

private theorem
  byte_toNat
    (x : UInt64)
  :
    (x &&& 255).toNat = x.toNat % 2 ^ 8
  :=
    by
    rw [UInt64.toNat_and, show (255 : UInt64).toNat = 2 ^ 8 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]

/-- The lowest set bit of a word of `k` bytes, a byte at a time: the engine's `trailing_zeros`. -/
private def
  scan
  :
    Nat → UInt64 → Nat
  | 0, _ => 0
  | k + 1, x => if x &&& 255 = 0 then 8 + scan k (x >>> 8) else
    let i := (x &&& 255).toNat
    have lt : i < lowBits.size := byte_lt x
    lowBits[i]

private theorem
  scan_spec
  :
    ∀ k (x : UInt64), x.toNat < 2 ^ (8 * k) → x.toNat ≠ 0 →
      x.toNat.testBit (scan k x) = true ∧ ∀ j < scan k x, x.toNat.testBit j = false
  :=
    by
    intro k
    induction k with
    | zero =>
      intro x lt nonzero
      exact absurd (Nat.lt_one_iff.mp lt) nonzero
    | succ k ih =>
      intro x lt nonzero
      have low : ∀ j < 8, x.toNat.testBit j = (x &&& 255).toNat.testBit j := fun j lt => by
        rw [byte_toNat, Nat.testBit_mod_two_pow, decide_eq_true lt, Bool.true_and]
      by_cases zero : x &&& 255 = 0
      · have byte : (x &&& 255).toNat = 0 := by
          rw [zero]
          rfl
        have shifted : (x >>> 8).toNat = x.toNat >>> 8 := by
          rw [UInt64.toNat_shiftRight]
          rfl
        have ⟨set, below⟩ := ih (x >>> 8) (by
            rw [shifted, Nat.shiftRight_eq_div_pow]
            exact Nat.div_lt_of_lt_mul (by
              rw [← Nat.pow_add]
              simpa [Nat.mul_succ, Nat.add_comm] using lt))
          (by
            rw [shifted, Nat.shiftRight_eq_div_pow]
            rw [byte_toNat] at byte
            omega)
        simp only [scan, zero, ↓reduceIte]
        refine ⟨by
          rw [shifted, Nat.testBit_shiftRight] at set
          exact set, fun j lt => ?_⟩
        by_cases small : j < 8
        · rw [low j small, byte]
          exact Nat.zero_testBit j
        · have := below (j - 8) (by omega)
          rw [shifted, Nat.testBit_shiftRight, show 8 + (j - 8) = j by omega] at this
          exact this
      · have byte : (x &&& 255).toNat ≠ 0 := fun eq => zero (UInt64.toNat_inj.mp (by
          rw [eq]
          rfl))
        have bound : (x &&& 255).toNat < 256 := by
          rw [byte_toNat]
          exact Nat.mod_lt _ (by decide : 2 ^ 8 > 0)
        have ⟨below, set⟩ := lowBit8_spec ⟨_, bound⟩
        simp only [
          scan,
          zero,
          ↓reduceIte,
          lowBits,
          Array.getElem_ofFn
        ]
        have set := set byte
        have small : lowBit8 (x &&& 255).toNat < 8 := by
          by_contra big
          have wide : 2 ^ 8 ≤ 2 ^ lowBit8 (x &&& 255).toNat := Nat.pow_le_pow_right (by decide) (by omega)
          rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound wide)] at set
          exact Bool.false_ne_true set
        exact ⟨by
          rw [low _ small]
          exact set, fun j lt => by
          rw [low j (by omega)]
          exact below ⟨j, by omega⟩ lt⟩

private theorem
  bits_ne_zero
    {h       : Hand}
    (nonzero : h.bits ≠ 0)
  :
    h.bits.toNat ≠ 0
  :=
    fun eq => nonzero (UInt64.toNat_inj.mp (by
      rw [eq]
      rfl))

private theorem
  scan_lt
    {h       : Hand}
    (nonzero : h.bits ≠ 0)
  :
    scan 7 h.bits < 52
  :=
    by
    by_contra big
    have := (scan_spec 7 h.bits (Nat.lt_trans h.small (by decide)) (bits_ne_zero nonzero)).1
    rw [testBit_high h (by omega)] at this
    exact Bool.false_ne_true this

private theorem
  log2_lt
    {h       : Hand}
    (nonzero : h.bits ≠ 0)
  :
    h.bits.log2.toNat < 52
  :=
    (Nat.log2_lt (bits_ne_zero nonzero)).mpr h.small

/-- The lowest card. -/
def
  min
    (h : Hand)
  :
    Option Card
  :=
    h.toFinset.min

/-- The highest card. -/
def
  max
    (h : Hand)
  :
    Option Card
  :=
    h.toFinset.max

private def
  minBits
    (h : Hand)
  :
    Option Card
  :=
    if nonzero : h.bits = 0 then none else some (Card.ofIndex ⟨scan 7 h.bits, scan_lt nonzero⟩)

private def
  maxBits
    (h : Hand)
  :
    Option Card
  :=
    if nonzero : h.bits = 0 then none else some (Card.ofIndex ⟨h.bits.log2.toNat, log2_lt nonzero⟩)

private theorem
  toFinset_eq_empty
    {h    : Hand}
    (zero : h.bits = 0)
  :
    h.toFinset = ∅
  :=
    by
    rw [bits_eq_zero.mp zero, toFinset_empty]

@[csimp]
theorem
  min_eq_minBits
  :
    @min = @minBits
  :=
    by
    funext h
    unfold min minBits
    split
    · next zero =>
        rw [toFinset_eq_empty zero]
        rfl
    · next nonzero =>
      have ⟨set, below⟩ := scan_spec 7 h.bits (Nat.lt_trans h.small (by decide)) (bits_ne_zero nonzero)
      refine min_eq_coe (by
        rw [mem_toFinset, contains_eq, Card.index_ofIndex]
        exact set) fun d mem => ?_
      rw [Card.le_iff, Card.index_ofIndex, Fin.le_def]
      change scan 7 h.bits ≤ d.index.val
      by_contra lt
      rw [mem_toFinset, contains_eq, below _ (by omega)] at mem
      exact Bool.false_ne_true mem

@[csimp]
theorem
  max_eq_maxBits
  :
    @max = @maxBits
  :=
    by
    funext h
    unfold max maxBits
    split
    · next zero =>
        rw [toFinset_eq_empty zero]
        rfl
    · next nonzero =>
      have set : h.bits.toNat.testBit h.bits.toNat.log2 = true := Nat.testBit_log2 (bits_ne_zero nonzero)
      refine max_eq_coe (by
        rw [mem_toFinset, contains_eq, Card.index_ofIndex]
        exact set) fun d mem => ?_
      rw [Card.le_iff, Card.index_ofIndex, Fin.le_def]
      by_contra lt
      have above : h.bits.toNat < 2 ^ d.index.val := (Nat.log2_lt (bits_ne_zero nonzero)).mp (Nat.lt_of_not_le lt)
      rw [mem_toFinset, contains_eq, Nat.testBit_lt_two_pow above] at mem
      exact Bool.false_ne_true mem

theorem
  min_mem
    {h  : Hand}
    {c  : Card}
    (eq : h.min = some c)
  :
    h.contains c = true
  :=
    mem_toFinset.mp (Finset.mem_of_min eq)

theorem
  min_le
    {h    : Hand}
    {c    : Card}
    {d    : Card}
    (eq   : h.min = some c)
    (held : h.contains d = true)
  :
    c ≤ d
  :=
    Finset.min_le_of_eq (mem_toFinset.mpr held) eq

theorem
  min_eq_none
    {h : Hand}
  :
    h.min = none ↔ h = empty
  :=
    by
    rw [← toFinset_injective.eq_iff, toFinset_empty]
    exact Finset.min_eq_top

/-- The lowest rank held: the engine's `hand.min_rank()`. -/
def
  minRank
    (h : Hand)
  :
    Option Rank
  :=
    h.min.map Card.rank

/-- The highest rank held: the engine's `hand.max_rank()`. -/
def
  maxRank
    (h : Hand)
  :
    Option Rank
  :=
    h.max.map Card.rank

theorem
  minRank_eq
    (h : Hand)
  :
    h.minRank = (h.toFinset.image Card.rank).min
  :=
    by
    unfold minRank
    cases eq : h.min with
    | none =>
      rw [min_eq_none.mp eq, toFinset_empty, Finset.image_empty]
      rfl
    | some c =>
      exact (min_eq_coe (Finset.mem_image_of_mem _ (mem_toFinset.mpr (min_mem eq))) fun r mem => by
        obtain ⟨d, held, rfl⟩ := Finset.mem_image.mp mem
        exact Card.rank_mono (min_le eq (mem_toFinset.mp held))).symm

theorem
  maxRank_eq
    (h : Hand)
  :
    h.maxRank = (h.toFinset.image Card.rank).max
  :=
    by
    unfold maxRank max
    cases eq : h.toFinset.max with
    | bot =>
      rw [Finset.max_eq_bot.mp eq, Finset.image_empty]
      rfl
    | coe c =>
      exact (max_eq_coe (Finset.mem_image_of_mem _ (Finset.mem_of_max eq)) fun r mem => by
        obtain ⟨d, held, rfl⟩ := Finset.mem_image.mp mem
        exact Card.rank_mono (Finset.le_max_of_eq held eq)).symm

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

/-- The engine's `Iterator for Hand`: a hand is its own iterator, yielding and removing its
lowest card until it is empty. -/
structure
  Iter
  where
    rest : Hand

instance
  :
    Std.Iterator Iter Id Card
  where
    IsPlausibleStep it
      | .yield it' c => it.internalState.rest.min = some c ∧ it'.internalState.rest = it.internalState.rest.remove c
      | .skip _ => False
      | .done => it.internalState.rest.min = none
    step it := pure (match it.internalState.rest.min with
      | none => .deflate ⟨.done, rfl⟩
      | some c => .deflate ⟨.yield ⟨⟨it.internalState.rest.remove c⟩⟩ c, rfl, rfl⟩)

private def
  Iter.finitenessRelation
  :
    Std.Iterators.FinitenessRelation Iter Id
  where
    Rel := InvImage (· < ·) fun it => it.internalState.rest.size
    wf  := InvImage.wf _ Nat.lt_wfRel.wf
    subrelation {it' it} plausible := by
      obtain ⟨step, succ, plausible⟩ := plausible
      cases step with
      | yield after c =>
        cases succ
        obtain ⟨eq, rest⟩ := plausible
        have shrinks := size_remove_lt (min_mem eq)
        rw [← rest] at shrinks
        exact shrinks
      | skip _ => exact plausible.elim
      | done => cases succ

instance
  :
    Std.Iterators.Finite Iter Id
  :=
    .of_finitenessRelation Iter.finitenessRelation

instance
  {n : Type → Type}
  [Monad n]
  :
    Std.IteratorLoop Iter Id n
  :=
    .defaultImplementation

/-- Iterates the cards low to high. -/
def
  iter
    (h : Hand)
  :
    Std.Iter (α := Iter) Card
  :=
    ⟨⟨h⟩⟩

instance
  {m : Type → Type}
  [Monad m]
  :
    ForIn m Hand Card
  :=
    ⟨fun h init f => ForIn.forIn h.iter init f⟩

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
