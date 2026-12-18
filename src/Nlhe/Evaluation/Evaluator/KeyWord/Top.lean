import Nlhe.Evaluation.Evaluator.Strength
import Nlhe.Evaluation.Evaluator.KeyNat

namespace Nlhe

namespace Evaluator

/-! The same key on machine words: masks in `UInt16`, the key in `UInt32`, no options. -/

theorem
  toNat_eq_zero
    {x : UInt16}
  :
    x.toNat = 0 ↔ x = 0
  :=
    ⟨fun e => UInt16.toNat_inj.mp (e.trans UInt16.toNat_zero.symm), fun e => e ▸ rfl⟩

theorem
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

theorem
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

theorem
  toNat_log2_add_one
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    (m.log2 + 1).toNat = m.log2.toNat + 1
  :=
    by
    have := log2_lt lt
    rw [UInt16.toNat_add, show (1 : UInt16).toNat = 1 from rfl]
    omega

theorem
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

theorem
  bit_ofTop
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    (Rank.ofTop m.toNat).bit = ((1 : UInt16) <<< m.log2).toNat
  :=
    by
    rw [← bit_toNat, toUInt16_ofTop lt]

/-- A mask of ranks held `k` times fits in thirteen bits. -/
theorem
  atLeast_masked_lt
    (h : Hand)
    (k : Nat)
    (y : UInt16)
  :
    (h.atLeast k &&& y).toNat < 8192
  :=
    masked_lt _ _ (h.atLeast_lt k)

theorem
  log2_atLeast_lt
    (h : Hand)
    (k : Nat)
    (y : UInt16)
  :
    (h.atLeast k &&& y).log2.toNat < 13
  :=
    log2_lt (atLeast_masked_lt h k y)

theorem
  toFin_ofTop_atLeast
    (h : Hand)
    (k : Nat)
    (y : UInt16)
  :
    (Rank.ofTop (h.atLeast k &&& y).toNat).toFin.val = (h.atLeast k &&& y).log2.toNat
  :=
    toFin_ofTop (atLeast_masked_lt h k y)

theorem
  bit_ofTop_atLeast
    (h : Hand)
    (k : Nat)
    (y : UInt16)
  :
    (Rank.ofTop (h.atLeast k &&& y).toNat).bit = ((1 : UInt16) <<< (h.atLeast k &&& y).log2).toNat
  :=
    bit_ofTop (atLeast_masked_lt h k y)

theorem
  oakMask_none
    (h : Hand)
    (n : Nat)
  :
    oakMask h n none = (h.atLeast n &&& 0x1FFF).toNat
  :=
    rfl

theorem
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

end Evaluator
end Nlhe
