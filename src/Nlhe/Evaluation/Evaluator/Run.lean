import Nlhe.Evaluation.Evaluator

namespace Nlhe

namespace Evaluator

/-- Only the thirteen rank bits of a mask are read. -/
theorem
  ofMask?_congr
    {m    : Nat}
    {m'   : Nat}
    (same : ∀ i < 13, m.testBit i = m'.testBit i)
  :
    Rank.ofMask? m = Rank.ofMask? m'
  :=
    by
    unfold Rank.ofMask?
    congr 1
    funext r
    exact same _ r.toFin.isLt

/-- `straights` on a sixteen-bit word, cut to the thirteen ranks. -/
abbrev
  straightsWord
    (r : UInt16)
  :
    UInt16
  :=
    r &&& (r <<< 1) &&& (r <<< 2) &&& (r <<< 3) &&& (r <<< 4) &&& 0x1FFF

/-- `run` on a sixteen-bit word. -/
def
  runBits
    (ranks : Nat)
  :
    Option Rank
  :=
    let r := ranks.toUInt16
    if straightsWord r != 0 then Rank.ofMask? (straightsWord r).toNat
    else if (0x100F : UInt16) &&& r == 0x100F then some .five
    else none

theorem
  testBit_toUInt16
    (ranks : Nat)
    (i     : Nat)
  :
    ranks.toUInt16.toNat.testBit i = (decide (i < 16) && ranks.testBit i)
  :=
    by
    rw [Nat.toUInt16_eq, UInt16.toNat_ofNat', Nat.testBit_mod_two_pow]

theorem
  testBit_shiftLeft_toUInt16
    (ranks : Nat)
    (k     : UInt16)
    (i     : Nat)
    (small : k.toNat < 16)
  :
    (ranks.toUInt16 <<< k).toNat.testBit i =
      (decide (i < 16) && decide (k.toNat ≤ i) && ranks.testBit (i - k.toNat))
  :=
    by
    rw [
      UInt16.toNat_shiftLeft,
      Nat.testBit_mod_two_pow,
      Nat.testBit_shiftLeft,
      testBit_toUInt16,
      Nat.mod_eq_of_lt small
    ]
    by_cases within : i < 16
    · have : i - k.toNat < 16 := by omega
      simp [within, this]
    · simp [within]

end Evaluator
end Nlhe
