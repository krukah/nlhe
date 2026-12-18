import Nlhe.Evaluation.Evaluator.Strength
import Nlhe.Evaluation.Evaluator.KeyNat
import Nlhe.Evaluation.Evaluator.KeyWord.Top
import Nlhe.Evaluation.Evaluator.Run

namespace Nlhe

namespace Evaluator

/-- `run` on a word: one past the top rank of the best straight, zero for none. -/
def
  runW
    (r : UInt16)
  :
    UInt16
  :=
    let bits := r &&& r <<< 1 &&& r <<< 2 &&& r <<< 3 &&& r <<< 4 &&& 0x1FFF
    if bits != 0 then bits.log2 + 1
    else if (0x100F : UInt16) &&& r == 0x100F then 4
    else 0

theorem
  run_runW
    (r : UInt16)
  :
    match run r.toNat with
    | none => runW r = 0
    | some top => (runW r).toNat = top.toFin.val + 1
  :=
    by
    rw [run_eq_runBits]
    unfold runBits runW
    simp only [UInt16.ofNat_toNat, Nat.toUInt16_eq]
    generalize hb : r &&& r <<< 1 &&& r <<< 2 &&& r <<< 3 &&& r <<< 4 &&& 0x1FFF = bits
    have lt : bits.toNat < 8192 := by
      rw [← hb, UInt16.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    by_cases zero : bits = 0
    · simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      split <;> simp_all
      obtain ⟨_, rfl⟩ := ‹_ ∧ Rank.five = _›
      rfl
    · have pos : bits.toNat % 8192 ≠ 0 := by rwa [Nat.mod_eq_of_lt lt, Ne, toNat_eq_zero]
      simp only [
        bne_iff_ne,
        ne_eq,
        zero,
        not_false_eq_true,
        ↓reduceIte,
        Rank.ofMask?_eq_ite,
        pos
      ]
      rw [
        Nat.mod_eq_of_lt lt,
        toFin_ofTop lt,
        UInt16.toNat_add,
        show (1 : UInt16).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by
          have := log2_lt lt
          omega)
      ]

/-- The key from its category, ranks and kickers. -/
@[inline]
def
  encW
    (cat : UInt32)
    (a   : UInt32)
    (b   : UInt32)
    (k   : UInt32)
  :
    UInt32
  :=
    (cat * 169 + a * 13 + b) * 8192 + k

theorem
  toNat_encW
    (cat       : UInt32)
    (a         : UInt32)
    (b         : UInt32)
    (k         : UInt32)
    (c8        : cat.toNat ≤ 8)
    (a13       : a.toNat < 13)
    (b13       : b.toNat < 13)
    (small     : k.toNat < 8192)
  :
    (encW cat a b k).toNat = enc cat.toNat a.toNat b.toNat k.toNat
  :=
    by
    unfold encW enc
    simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]
    have : (cat.toNat * 169 + a.toNat * 13 + b.toNat) * 8192 + k.toNat < 2 ^ 32 := by
      have : cat.toNat * 169 + a.toNat * 13 + b.toNat ≤ 8 * 169 + 12 * 13 + 12 := by omega
      omega
    omega

/-- The kickers as a word. -/
@[inline]
def
  kickW
    (pool      : UInt16)
    (used      : UInt16)
    (n         : Nat)
  :
    UInt32
  :=
    (highest (pool &&& (0x1FFF ^^^ used)).toNat n % 8192).toUInt32

theorem
  toNat_kickW
    (pool      : UInt16)
    (used      : UInt16)
    (n         : Nat)
  :
    (kickW pool used n).toNat = kick pool.toNat used.toNat n
  :=
    by
    rw [
      kickW,
      kick,
      Nat.toUInt32_eq,
      UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      UInt16.toNat_and,
      UInt16.toNat_xor
    ]
    rfl

/-- The ranks of the flush suit, zero for none. -/
def
  flushW
    (h : Hand)
  :
    UInt16
  :=
    if 5 ≤ (h.of .c).size then (h.of .c).ranks else if 5 ≤ (h.of .d).size then (h.of .d).ranks
    else if 5 ≤ (h.of .h).size then (h.of .h).ranks else if 5 ≤ (h.of .s).size then (h.of .s).ranks else 0

theorem
  toNat_flushW
    (h : Hand)
  :
    (flushW h).toNat = ((flushSuit h).map fun u => (h.of u).ranks.toNat).getD 0
  :=
    by
    unfold flushW flushSuit
    rw [show Suit.all.toList = [.c, .d, .h, .s] from rfl]
    simp only [List.find?_cons, List.find?_nil]
    split_ifs <;> simp [*]

end Evaluator
end Nlhe
