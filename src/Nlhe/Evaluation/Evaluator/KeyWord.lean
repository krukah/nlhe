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
