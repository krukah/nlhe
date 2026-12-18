import Nlhe.Evaluation.Evaluator
import Nlhe.Evaluation.Evaluator.Ranking

namespace Nlhe

namespace Evaluator

/-- Keeps the `n` highest bits of a rank mask. -/
def
  highest
    (mask : Nat)
    (n    : Nat)
  :
    Nat
  :=
    ((Rank.all.toList.reverse.filter fun r => mask.testBit r.toFin.val).take n).foldl (fun m r => m ||| r.bit) 0

/-- Ranks that may serve as kickers. A flush draws its kickers from the flush suit alone, or an
off-suit card could outrank a card that is in the flush. -/
def
  eligible
    (h     : Hand)
    (value : Ranking)
  :
    Nat
  :=
    let pool :=
      match value with
      | .flush _ => ((flushSuit h).map fun suit => (h.of suit).ranks.toNat).getD 0
      | _ => h.ranks.toNat
    pool &&& (0b1111111111111 ^^^ value.used)

/-- Walks the ranks high to low on a machine word, keeping the first `n` held. -/
private def
  highestGo
    (mask : UInt16)
  :
    List Rank → Nat → UInt16 → UInt16
  | [], _, acc => acc
  | r :: rest, n, acc =>
    match n with
    | 0 => acc
    | n + 1 =>
      let b : UInt16 := 1 <<< r.toFin.val.toUInt16
      if mask &&& b != 0 then highestGo mask rest n (acc ||| b) else highestGo mask rest (n + 1) acc

theorem
  bit_toNat
    (r : Rank)
  :
    ((1 : UInt16) <<< r.toFin.val.toUInt16).toNat = r.bit
  :=
    by
    revert r
    decide

private theorem
  highestGo_eq
    (mask : UInt16)
    (l    : List Rank)
    (n    : Nat)
    (acc  : UInt16)
  :
    (highestGo mask l n acc).toNat =
      ((l.filter fun r => mask.toNat.testBit r.toFin.val).take n).foldl (fun m r => m ||| r.bit) acc.toNat
  :=
    by
    induction l generalizing n acc with
    | nil => cases n <;> rfl
    | cons r rest ih =>
      cases n with
      | zero => simp [highestGo]
      | succ n =>
        have held :
            (mask &&& 1 <<< r.toFin.val.toUInt16 != 0)
              = mask.toNat.testBit r.toFin.val := by
          have := Hand.and_two_pow_eq_zero mask.toNat r.toFin.val
          rw [
            ← Nat.one_shiftLeft,
            ← Rank.bit,
            ← bit_toNat,
            ← UInt16.toNat_and,
            ← UInt16.toNat_zero,
            UInt16.toNat_inj
          ] at this
          cases on : mask.toNat.testBit r.toFin.val <;> simp_all
        by_cases on : mask.toNat.testBit r.toFin.val
        · simp only [
            highestGo,
            held,
            on,
            ite_true,
            ih,
            List.filter_cons,
            List.take_succ_cons,
            List.foldl_cons,
            UInt16.toNat_or,
            bit_toNat
          ]
        · simp only [
            highestGo,
            held,
            on,
            ih,
            List.filter_cons,
            Bool.false_eq_true,
            ite_false
          ]

private def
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

/-- `highest` of every 13-bit mask for one to four kickers, built once at startup. -/
private def
  highestTable
  :
    Array Nat
  :=
    Array.ofFn (n := 4 * 8192) fun i => highestBits (i.val % 8192) (i.val / 8192 + 1)

private theorem
  size_highestTable
  :
    highestTable.size = 4 * 8192
  :=
    Array.size_ofFn

private theorem
  getElem_highestTable
    (i  : Nat)
    (lt : i < highestTable.size)
  :
    highestTable[i] = highestBits (i % 8192) (i / 8192 + 1)
  :=
    Array.getElem_ofFn ..

/-- `highest` by one lookup where the table covers it. -/
private def
  highestTab
    (mask : Nat)
    (n    : Nat)
  :
    Nat
  :=
    if small : mask < 8192 ∧ 1 ≤ n ∧ n ≤ 4 then
      highestTable[(n - 1) * 8192 + mask]'(by
        rw [size_highestTable]
        omega)
    else highestBits mask n

@[csimp]
theorem
  highest_eq_highestTab
  :
    @highest = @highestTab
  :=
    by
    rw [highest_eq_highestBits]
    funext mask n
    unfold highestTab
    split
    · next small =>
      rw [getElem_highestTable]
      congr 1 <;> omega
    · rfl

/-- `Ranking.used` on a sixteen-bit word. -/
private def
  usedBits
  :
    Ranking → UInt16
  | .twoPair hi lo => 1 <<< hi.toFin.val.toUInt16 ||| 1 <<< lo.toFin.val.toUInt16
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

def
  kickers
    (h     : Hand)
    (value : Ranking)
  :
    Kickers
  :=
    match value.nKickers with
    | 0 => .empty
    | n => .ofNat (highest (eligible h value) n)

end Evaluator
end Nlhe
