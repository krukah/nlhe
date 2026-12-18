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
def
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

theorem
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
