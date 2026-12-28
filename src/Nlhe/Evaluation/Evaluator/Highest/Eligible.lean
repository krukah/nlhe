import Nlhe.Evaluation.Evaluator.Highest

namespace Nlhe

namespace Evaluator

/-- `Ranking.used` on a sixteen-bit word. -/
private def
  usedBits
  :
    Ranking → UInt16
  | .twoPair high low => 1 <<< high.toFin.val.toUInt16 ||| 1 <<< low.toFin.val.toUInt16
  | .highCard r | .onePair r | .fourOAK r | .threeOAK r | .flush r => 1 <<< r.toFin.val.toUInt16
  | _ => 0

private theorem
  usedBits_toNat
    (value : Ranking)
  :
    (usedBits value).toNat = value.used
  :=
    by
    cases value <;> simp only [usedBits, Ranking.used, UInt16.toNat_or, bit_toNat] <;> rfl

/-- `eligible` on a sixteen-bit word. -/
private def
  eligibleBits
    (h     : Hand)
    (value : Ranking)
  :
    Nat
  :=
    let pool : UInt16 :=
      match value with
      | .flush _ => ((flushSuit h).map fun suit => (h.of suit).ranks).getD 0
      | _ => h.ranks
    (pool &&& (0x1FFF ^^^ usedBits value)).toNat

@[csimp]
theorem
  eligible_eq_eligibleBits
  :
    @eligible = @eligibleBits
  :=
    by
    funext h value
    have pool :
        ∀ x : UInt16,
          (x &&& (0x1FFF ^^^ usedBits value)).toNat = x.toNat &&& (0b1111111111111 ^^^ value.used) := fun x => by
      rw [UInt16.toNat_and, UInt16.toNat_xor, usedBits_toNat]
      rfl
    unfold eligible eligibleBits
    cases value <;> simp only [pool]
    cases flushSuit h <;> rfl

end Evaluator
end Nlhe
