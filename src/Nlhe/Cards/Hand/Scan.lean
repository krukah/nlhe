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
def
  lowBit8
    (b : Nat)
  :
    Nat
  :=
    ((List.range 8).find? b.testBit).getD 8

set_option maxRecDepth 8192 in
theorem
  lowBit8_spec
  :
    ∀ b : Fin 256,
      (∀ j : Fin 8, j.val < lowBit8 b → b.val.testBit j = false) ∧
        (b.val ≠ 0 → b.val.testBit (lowBit8 b) = true)
  :=
    by
    decide

def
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

theorem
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

end Hand
end Nlhe
