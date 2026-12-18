import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Finset
import Nlhe.Cards.Hand.Ops
import Nlhe.Cards.Hand.Size
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Of

namespace Nlhe

namespace Hand

/-! ### Lowest and highest card -/

theorem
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

theorem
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
def
  scan
  :
    Nat → UInt64 → Nat
  | 0, _ => 0
  | k + 1, x => if x &&& 255 = 0 then 8 + scan k (x >>> 8) else
    let i := (x &&& 255).toNat
    have lt : i < lowBits.size := byte_lt x
    lowBits[i]

/-- `i` is the lowest set bit of `x`: it is set, and every bit below it is clear. -/
abbrev
  Lowest
    (x : Nat)
    (i : Nat)
  :
    Prop
  :=
    x.testBit i = true ∧ ∀ j < i, x.testBit j = false

private theorem
  testBit_byte
    (x  : UInt64)
    {j  : Nat}
    (lt : j < 8)
  :
    x.toNat.testBit j = (x &&& 255).toNat.testBit j
  :=
    by
    rw [byte_toNat, Nat.testBit_mod_two_pow, decide_eq_true lt, Bool.true_and]

private theorem
  shift_toNat
    (x : UInt64)
  :
    (x >>> 8).toNat = x.toNat >>> 8
  :=
    by
    rw [UInt64.toNat_shiftRight]
    rfl

private theorem
  shift_lt
    {x  : UInt64}
    {k  : Nat}
    (lt : x.toNat < 2 ^ (8 * (k + 1)))
  :
    (x >>> 8).toNat < 2 ^ (8 * k)
  :=
    by
    rw [shift_toNat, Nat.shiftRight_eq_div_pow]
    refine Nat.div_lt_of_lt_mul ?_
    rw [← Nat.pow_add]
    simpa [Nat.mul_succ, Nat.add_comm] using lt

private theorem
  shift_ne_zero
    {x       : UInt64}
    (byte    : (x &&& 255).toNat = 0)
    (nonzero : x.toNat ≠ 0)
  :
    (x >>> 8).toNat ≠ 0
  :=
    by
    rw [shift_toNat, Nat.shiftRight_eq_div_pow]
    rw [byte_toNat] at byte
    omega

/-- A byte with a bit set has its lowest bit among its eight. -/
private theorem
  lowBit8_lt
    {b     : Nat}
    (bound : b < 256)
    (set   : b.testBit (lowBit8 b) = true)
  :
    lowBit8 b < 8
  :=
    by
    by_contra big
    have wide : 2 ^ 8 ≤ 2 ^ lowBit8 b := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le bound wide)] at set
    exact Bool.false_ne_true set

/-- Past a clear low byte, the lowest bit is eight above the lowest bit of the rest. -/
private theorem
  lowest_skip
    {x     : UInt64}
    {i     : Nat}
    (byte  : (x &&& 255).toNat = 0)
    (above : Lowest (x >>> 8).toNat i)
  :
    Lowest x.toNat (8 + i)
  :=
    by
    obtain ⟨set, below⟩ := above
    rw [shift_toNat] at set below
    rw [Nat.testBit_shiftRight] at set
    refine ⟨set, fun j lt => ?_⟩
    by_cases small : j < 8
    · rw [testBit_byte x small, byte]
      exact Nat.zero_testBit j
    · have := below (j - 8) (by omega)
      rw [Nat.testBit_shiftRight, show 8 + (j - 8) = j by omega] at this
      exact this

/-- A low byte with a bit set holds the lowest bit, where the byte table says. -/
private theorem
  lowest_byte
    {x    : UInt64}
    (byte : (x &&& 255).toNat ≠ 0)
  :
    Lowest x.toNat (lowBit8 (x &&& 255).toNat)
  :=
    by
    have bound : (x &&& 255).toNat < 256 := by
      rw [byte_toNat]
      exact Nat.mod_lt _ (by decide : 2 ^ 8 > 0)
    obtain ⟨below, set⟩ := lowBit8_spec ⟨_, bound⟩
    have set := set byte
    have small := lowBit8_lt bound set
    refine ⟨(testBit_byte x small).trans set, fun j lt => ?_⟩
    rw [testBit_byte x (by omega)]
    exact below ⟨j, by omega⟩ lt

theorem
  toNat_ne_zero
    {x       : UInt64}
    (nonzero : x ≠ 0)
  :
    x.toNat ≠ 0
  :=
    fun eq => nonzero (UInt64.toNat_inj.mp (by
      rw [eq]
      rfl))

theorem
  scan_spec
  :
    ∀ k (x : UInt64), x.toNat < 2 ^ (8 * k) → x.toNat ≠ 0 → Lowest x.toNat (scan k x)
  :=
    by
    intro k
    induction k with
    | zero =>
      intro x lt nonzero
      exact absurd (Nat.lt_one_iff.mp lt) nonzero
    | succ k ih =>
      intro x lt nonzero
      by_cases zero : x &&& 255 = 0
      · have byte : (x &&& 255).toNat = 0 := congrArg UInt64.toNat zero
        simp only [scan, zero, ↓reduceIte]
        exact lowest_skip byte (ih _ (shift_lt lt) (shift_ne_zero byte nonzero))
      · have byte : (x &&& 255).toNat ≠ 0 := toNat_ne_zero zero
        simp only [
          scan,
          zero,
          ↓reduceIte,
          lowBits,
          Array.getElem_ofFn
        ]
        exact lowest_byte byte

theorem
  bits_ne_zero
    {h       : Hand}
    (nonzero : h.bits ≠ 0)
  :
    h.bits.toNat ≠ 0
  :=
    toNat_ne_zero nonzero

theorem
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

theorem
  log2_lt
    {h       : Hand}
    (nonzero : h.bits ≠ 0)
  :
    h.bits.log2.toNat < 52
  :=
    (Nat.log2_lt (bits_ne_zero nonzero)).mpr h.small

end Hand
end Nlhe
