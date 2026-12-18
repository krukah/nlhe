import Nlhe.Evaluation.Evaluator.Strength
import Nlhe.Evaluation.Evaluator.KeyNat

namespace Nlhe

namespace Evaluator

/-! The same key on machine words: masks in `UInt16`, the key in `UInt32`, no options. -/

private theorem
  toNat_eq_zero
    {x : UInt16}
  :
    x.toNat = 0 ↔ x = 0
  :=
    ⟨fun e => UInt16.toNat_inj.mp (e.trans UInt16.toNat_zero.symm), fun e => e ▸ rfl⟩

private theorem
  masked_lt
    (x   : UInt16)
    (y   : UInt16)
    (lt  : x.toNat < 8192)
  :
    (x &&& y).toNat < 8192
  :=
    by
    rw [UInt16.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left lt

private theorem
  log2_lt
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    m.log2.toNat < 13
  :=
    by
    change m.toNat.log2 < 13
    rcases Nat.eq_zero_or_pos m.toNat with zero | pos
    · rw [zero]
      decide
    · exact (Nat.log2_lt (Nat.pos_iff_ne_zero.mp pos)).mpr lt

private theorem
  toFin_ofTop
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    (Rank.ofTop m.toNat).toFin.val = m.log2.toNat
  :=
    Rank.toFin_ofTop lt

private theorem
  toUInt16_ofTop
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    (Rank.ofTop m.toNat).toFin.val.toUInt16 = m.log2
  :=
    by
    rw [toFin_ofTop lt, Nat.toUInt16_eq, UInt16.ofNat_toNat]

private theorem
  bit_ofTop
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    (Rank.ofTop m.toNat).bit = ((1 : UInt16) <<< m.log2).toNat
  :=
    by
    rw [← bit_toNat, toUInt16_ofTop lt]

private theorem
  oakMask_none
    (h : Hand)
    (n : Nat)
  :
    oakMask h n none = (h.atLeast n &&& 0x1FFF).toNat
  :=
    rfl

private theorem
  oakMask_ofTop
    (h  : Hand)
    (n  : Nat)
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    oakMask h n (some (Rank.ofTop m.toNat)) = (h.atLeast n &&& (0x1FFF ^^^ (1 : UInt16) <<< m.log2)).toNat
  :=
    by
    rw [oakMask, skipMask, toUInt16_ofTop lt]

/-- `run` on a word: one past the top rank of the best straight, zero for none. -/
private def
  runW
    (r : UInt16)
  :
    UInt16
  :=
    let bits := r &&& r <<< 1 &&& r <<< 2 &&& r <<< 3 &&& r <<< 4 &&& 0x1FFF
    if bits != 0 then bits.log2 + 1
    else if (0x100F : UInt16) &&& r == 0x100F then 4
    else 0

private theorem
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
private def
  encW
    (cat : UInt32)
    (a   : UInt32)
    (b   : UInt32)
    (k   : UInt32)
  :
    UInt32
  :=
    (cat * 169 + a * 13 + b) * 8192 + k

private theorem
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
private def
  kickW
    (pool      : UInt16)
    (used      : UInt16)
    (n         : Nat)
  :
    UInt32
  :=
    (highest (pool &&& (0x1FFF ^^^ used)).toNat n % 8192).toUInt32

private theorem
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
private def
  flushW
    (h : Hand)
  :
    UInt16
  :=
    if 5 ≤ (h.of .c).size then (h.of .c).ranks else if 5 ≤ (h.of .d).size then (h.of .d).ranks
    else if 5 ≤ (h.of .h).size then (h.of .h).ranks else if 5 ≤ (h.of .s).size then (h.of .s).ranks else 0

private theorem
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

/-- `keyLow` on words. -/
private def
  keyLowW
    (h : Hand)
  :
    UInt32
  :=
    let r1 := h.ranks
    let s := runW r1
    if s ≠ 0 then encW 4 (s - 1).toUInt32 0 0 else
    let t := h.atLeast 3 &&& 0x1FFF
    if t ≠ 0 then encW 3 t.log2.toUInt32 0 (kickW r1 (1 <<< t.log2) 2) else
    let p := h.atLeast 2 &&& 0x1FFF
    if p ≠ 0 then
      let lo := h.atLeast 2 &&& ((0x1FFF : UInt16) ^^^ (1 : UInt16) <<< p.log2)
      if lo ≠ 0 then
        encW 2 p.log2.toUInt32 lo.log2.toUInt32 (kickW r1 ((1 : UInt16) <<< p.log2 ||| (1 : UInt16) <<< lo.log2) 1)
      else encW 1 p.log2.toUInt32 0 (kickW r1 (1 <<< p.log2) 3)
    else
    let c := h.atLeast 1 &&& 0x1FFF
    if c ≠ 0 then encW 0 c.log2.toUInt32 0 (kickW r1 (1 <<< c.log2) 4) else 0

/-- `keyNat` on words. -/
def
  keyWord
    (h : Hand)
  :
    UInt32
  :=
    let f := flushW h
    let sf := runW f
    if sf ≠ 0 then encW 8 (sf - 1).toUInt32 0 0 else
    let q := h.atLeast 4 &&& 0x1FFF
    if q ≠ 0 then encW 7 q.log2.toUInt32 0 (kickW h.ranks (1 <<< q.log2) 1) else
    let t := h.atLeast 3 &&& 0x1FFF
    let fp := h.atLeast 2 &&& ((0x1FFF : UInt16) ^^^ (1 : UInt16) <<< t.log2)
    if t ≠ 0 ∧ fp ≠ 0 then encW 6 t.log2.toUInt32 fp.log2.toUInt32 0 else
    if f = 0 then keyLowW h
    else encW 5 f.log2.toUInt32 0 (kickW f (1 <<< f.log2) 4)

private theorem
  kick_lt
    (pool : Nat)
    (used : Nat)
    (n    : Nat)
  :
    kick pool used n < 8192
  :=
    Nat.mod_lt _ (by decide)

private theorem
  run_some
    {r   : UInt16}
    {top : Rank}
    (eq  : run r.toNat = some top)
  :
    ((runW r - 1).toUInt32).toNat = top.toFin.val ∧ runW r ≠ 0
  :=
    by
    have := run_runW r
    rw [eq] at this
    refine ⟨?_, fun zero => by
      rw [zero] at this
      simp at this⟩
    rw [
      UInt16.toNat_toUInt32,
      UInt16.toNat_sub_of_le _ _ (by
        rw [UInt16.le_iff_toNat_le]
        simp [this]),
      this
    ]
    rfl

private theorem
  toNat_keyLowW
    (h : Hand)
  :
    (keyLowW h).toNat = keyLow h
  :=
    by
    have l1 := masked_lt (h.atLeast 1) 0x1FFF (h.atLeast_lt 1)
    have l2 := masked_lt (h.atLeast 2) 0x1FFF (h.atLeast_lt 2)
    have l3 := masked_lt (h.atLeast 3) 0x1FFF (h.atLeast_lt 3)
    have l4 := masked_lt (h.atLeast 2) ((0x1FFF : UInt16) ^^^ (1 : UInt16) <<< (h.atLeast 2 &&& 0x1FFF).log2)
      (h.atLeast_lt 2)
    have b1 := log2_lt l1
    have b2 := log2_lt l2
    have b3 := log2_lt l3
    have b4 := log2_lt l4
    unfold keyLowW keyLow
    rcases hr : run h.ranks.toNat with _ | top
    · have zero : runW h.ranks = 0 := by
        have := run_runW h.ranks
        rwa [hr] at this
      simp only [
        zero,
        ne_eq,
        not_true_eq_false,
        ↓reduceIte,
        oakMask_none
      ]
      simp only [oakMask_ofTop h 2 l2, toNat_eq_zero]
      split_ifs
      all_goals simp only [
        UInt16.toNat_toUInt32,
        toNat_kickW,
        toFin_ofTop l1,
        toFin_ofTop l2,
        toFin_ofTop l3,
        toFin_ofTop l4,
        bit_ofTop l1,
        bit_ofTop l2,
        bit_ofTop l3,
        bit_ofTop l4,
        UInt16.toNat_or,
        encW,
        enc,
        kick,
        UInt32.toNat_add,
        UInt32.toNat_mul,
        UInt32.reduceToNat
      ]
      all_goals omega
    · obtain ⟨val, nonzero⟩ := run_some hr
      simp only [nonzero, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [
        toNat_encW _ _ _ _ (by decide) (by
          rw [val]
          exact top.toFin.isLt) (by decide) (by decide),
        val
      ]
      rfl

private theorem
  flushW_lt
    (h : Hand)
  :
    (flushW h).toNat < 8192
  :=
    by
    unfold flushW
    split_ifs <;> first | exact Hand.ranks_lt _ | decide

theorem
  toNat_keyWord
    (h : Hand)
  :
    (keyWord h).toNat = keyNat h
  :=
    by
    have l2 := masked_lt (h.atLeast 2) 0x1FFF (h.atLeast_lt 2)
    have l3 := masked_lt (h.atLeast 3) 0x1FFF (h.atLeast_lt 3)
    have l4 := masked_lt (h.atLeast 4) 0x1FFF (h.atLeast_lt 4)
    have l5 := masked_lt (h.atLeast 2) ((0x1FFF : UInt16) ^^^ (1 : UInt16) <<< (h.atLeast 3 &&& 0x1FFF).log2)
      (h.atLeast_lt 2)
    have lf := flushW_lt h
    have b3 := log2_lt l3
    have b4 := log2_lt l4
    have b5 := log2_lt l5
    have bf := log2_lt lf
    unfold keyWord keyNat
    rw [← toNat_flushW]
    dsimp only
    rcases hr : run (flushW h).toNat with _ | top
    · have zero : runW (flushW h) = 0 := by
        have := run_runW (flushW h)
        rwa [hr] at this
      simp only [
        zero,
        ne_eq,
        not_true_eq_false,
        ↓reduceIte,
        oakMask_none,
        Nat.mod_eq_of_lt lf
      ]
      simp only [oakMask_ofTop h 2 l3, toNat_eq_zero]
      split_ifs
      all_goals simp only [
        UInt16.toNat_toUInt32,
        toNat_kickW,
        toFin_ofTop l3,
        toFin_ofTop l4,
        toFin_ofTop l5,
        toFin_ofTop lf,
        bit_ofTop l4,
        bit_ofTop lf,
        encW,
        enc,
        kick,
        UInt32.toNat_add,
        UInt32.toNat_mul,
        UInt32.reduceToNat,
        toNat_keyLowW
      ]
      all_goals omega
    · obtain ⟨val, nonzero⟩ := run_some hr
      simp only [nonzero, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [
        toNat_encW _ _ _ _ (by decide) (by
          rw [val]
          exact top.toFin.isLt) (by decide) (by decide),
        val
      ]
      rfl

end Evaluator
end Nlhe
