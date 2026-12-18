import Nlhe.Evaluation.Evaluator

namespace Nlhe

namespace Evaluator

/-- The ranks other than `skip`, as a 13-bit word. -/
def
  skipMask
  :
    Option Rank → UInt16
  | none => 0x1FFF
  | some s => (0x1FFF : UInt16) ^^^ ((1 : UInt16) <<< s.toFin.val.toUInt16)

private theorem
  testBit_skipMask
    (skip : Option Rank)
    (r    : Rank)
  :
    (skipMask skip).toNat.testBit r.toFin = (some r != skip)
  :=
    by
    cases skip with
    | none =>
      revert r
      decide
    | some s =>
      revert r s
      decide

/-- `oak` as the top bit of the rank-count mask, the skipped rank cleared. -/
def
  oakBits
    (h    : Hand)
    (n    : Nat)
    (skip : Option Rank)
  :
    Option Rank
  :=
    Rank.ofMask? (h.atLeast n &&& skipMask skip).toNat

@[csimp]
theorem
  oak_eq_oakBits
  :
    @oak = @oakBits
  :=
    by
    funext h n skip
    rw [oak, oakBits, Rank.ofMask?]
    congr 1
    funext r
    rw [
      UInt16.toNat_and,
      Nat.testBit_and,
      Hand.testBit_atLeast,
      testBit_skipMask,
      Bool.and_comm
    ]

end Evaluator
end Nlhe
