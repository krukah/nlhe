import Nlhe.Evaluation.Evaluator.Highest

namespace Nlhe

namespace Evaluator

def
  highestBits
    (mask : Nat)
    (n    : Nat)
  :
    Nat
  :=
    (highestGo mask.toUInt16 Rank.all.toList.reverse n 0).toNat

theorem
  highest_eq_highestBits
  :
    @highest = @highestBits
  :=
    by
    funext mask n
    have low :
        ∀ r : Rank, mask.toUInt16.toNat.testBit r.toFin.val = mask.testBit r.toFin.val := fun r => by
      rw [
        Nat.toUInt16_eq,
        UInt16.toNat_ofNat',
        Nat.testBit_mod_two_pow,
        decide_eq_true (Nat.lt_trans r.toFin.isLt (by decide)),
        Bool.true_and
      ]
    simp only [
      highest,
      highestBits,
      highestGo_eq,
      low,
      UInt16.toNat_zero
    ]

end Evaluator
end Nlhe
