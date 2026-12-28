import Nlhe.Evaluation.Evaluator.Strength
import Nlhe.Evaluation.Evaluator.KeyNat
import Nlhe.Evaluation.Evaluator.KeyWord.Top
import Nlhe.Evaluation.Evaluator.KeyWord.Parts

namespace Nlhe

namespace Evaluator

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
  runW_eq_zero_of_run
    {r    : UInt16}
    (none : run r.toNat = none)
  :
    runW r = 0
  :=
    by
    have := run_runW r
    rwa [none] at this

/-- A straight's key from its top rank, on words. -/
private theorem
  toNat_encW_run
    {r   : UInt16}
    {top : Rank}
    (cat : UInt32)
    (c8  : cat.toNat ≤ 8)
    (eq  : run r.toNat = some top)
  :
    (encW cat (runW r - 1).toUInt32 0 0).toNat = enc cat.toNat top.toFin.val 0 0
  :=
    by
    obtain ⟨val, -⟩ := run_some eq
    rw [toNat_encW _ _ _ _ c8 (val ▸ top.toFin.isLt) (by decide) (by decide), val]
    rfl

private theorem
  toNat_keyLowW
    (h : Hand)
  :
    (keyLowW h).toNat = keyLow h
  :=
    by
    have b1 := log2_atLeast_lt h 1 0x1FFF
    have b2 := log2_atLeast_lt h 2 0x1FFF
    have b3 := log2_atLeast_lt h 3 0x1FFF
    have b4 := log2_atLeast_lt h 2 ((0x1FFF : UInt16) ^^^ (1 : UInt16) <<< (h.atLeast 2 &&& 0x1FFF).log2)
    unfold keyLowW keyLow
    rcases found : run h.ranks.toNat with _ | top
    · simp only [
        runW_eq_zero_of_run found,
        ne_eq,
        not_true_eq_false,
        ↓reduceIte,
        oakMask_none
      ]
      simp only [oakMask_ofTop h 2 (atLeast_masked_lt h 2 0x1FFF), toNat_eq_zero]
      split_ifs <;> simp only [
        UInt16.toNat_toUInt32,
        toNat_kickW,
        toFin_ofTop_atLeast,
        bit_ofTop_atLeast,
        UInt16.toNat_or,
        encW,
        enc,
        kick,
        UInt32.toNat_add,
        UInt32.toNat_mul,
        UInt32.reduceToNat
      ] <;> omega
    · simp only [(run_some found).2, ne_eq, not_false_eq_true, ↓reduceIte]
      exact toNat_encW_run 4 (by decide) found

private theorem
  flushW_lt
    (h : Hand)
  :
    (flushW h).toNat < 8192
  :=
    by
    unfold flushW
    split_ifs <;> first | exact Hand.ranks_lt _ | decide

/-- Without a straight flush, the word key agrees with the number key. -/
private theorem
  toNat_keyWord_none
    (h    : Hand)
    (none : run (flushW h).toNat = none)
  :
    (keyWord h).toNat = keyNat h
  :=
    by
    have lf := flushW_lt h
    have b3 := log2_atLeast_lt h 3 0x1FFF
    have b4 := log2_atLeast_lt h 4 0x1FFF
    have b5 := log2_atLeast_lt h 2 ((0x1FFF : UInt16) ^^^ (1 : UInt16) <<< (h.atLeast 3 &&& 0x1FFF).log2)
    have bf := log2_lt lf
    unfold keyWord keyNat
    rw [← toNat_flushW]
    dsimp only
    rw [none]
    simp only [
      runW_eq_zero_of_run none,
      ne_eq,
      not_true_eq_false,
      ↓reduceIte,
      oakMask_none,
      Nat.mod_eq_of_lt lf
    ]
    simp only [oakMask_ofTop h 2 (atLeast_masked_lt h 3 0x1FFF), toNat_eq_zero]
    split_ifs <;> simp only [
      UInt16.toNat_toUInt32,
      toNat_kickW,
      toFin_ofTop_atLeast,
      toFin_ofTop lf,
      bit_ofTop_atLeast,
      bit_ofTop lf,
      encW,
      enc,
      kick,
      UInt32.toNat_add,
      UInt32.toNat_mul,
      UInt32.reduceToNat,
      toNat_keyLowW
    ] <;> omega

theorem
  toNat_keyWord
    (h : Hand)
  :
    (keyWord h).toNat = keyNat h
  :=
    by
    rcases found : run (flushW h).toNat with _ | top
    · exact toNat_keyWord_none h found
    · unfold keyWord keyNat
      rw [← toNat_flushW]
      dsimp only
      rw [found]
      simp only [(run_some found).2, ne_eq, not_false_eq_true, ↓reduceIte]
      exact toNat_encW_run 8 (by decide) found

end Evaluator
end Nlhe
