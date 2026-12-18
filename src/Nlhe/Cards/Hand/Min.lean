import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Finset
import Nlhe.Cards.Hand.Ops
import Nlhe.Cards.Hand.Size
import Nlhe.Cards.Hand.Suit

namespace Nlhe

namespace Hand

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

end Hand
end Nlhe
