import Nlhe.Cards.Rank

namespace Nlhe

namespace Rank

/-- One bit in a 13-bit rank mask: the engine's `u16::from(rank)`. -/
def
  bit
    (r : Rank)
  :
    Nat
  :=
    1 <<< r.toFin.val

/-- Highest rank set in a 13-bit rank mask. -/
def
  ofMask?
    (mask : Nat)
  :
    Option Rank
  :=
    all.toList.reverse.find? fun r => mask.testBit r.toFin.val

private theorem
  reverse_all
  :
    all.toList.reverse = [ace, king, queen, jack, ten, nine, eight, seven, six, five, four, three, two]
  :=
    rfl

theorem
  ofMask?_eq_none
    {m    : Nat}
    (zero : m % 8192 = 0)
  :
    ofMask? m = none
  :=
    by
    have off : ∀ j, j < 13 → m.testBit j = false := fun j lt => by
      have := Nat.testBit_mod_two_pow m 13 j
      rw [
        show 2 ^ 13 = 8192 from rfl,
        zero,
        Nat.zero_testBit,
        decide_eq_true lt,
        Bool.true_and
      ] at this
      exact this.symm
    rw [ofMask?, reverse_all]
    simp [toFin, off]

private theorem
  ofMask?_top
    {m     : Nat}
    (k     : Fin 13)
    (top   : m.testBit k = true)
    (above : ∀ j, k.val < j → j < 13 → m.testBit j = false)
  :
    ofMask? m = some (ofFin k)
  :=
    by
    rw [ofMask?, reverse_all]
    fin_cases k <;> simp [
      toFin,
      top,
      above,
      ofFin,
      all
    ]

theorem
  ofMask?_eq_log2
    {m   : Nat}
    (pos : m % 8192 ≠ 0)
  :
    ofMask? m = some (ofFin ⟨(m % 8192).log2, (Nat.log2_lt pos).mpr (Nat.mod_lt _ (by decide))⟩)
  :=
    by
    have low : ∀ j, j < 13 → m.testBit j = (m % 8192).testBit j := fun j lt => by
      rw [show 8192 = 2 ^ 13 from rfl, Nat.testBit_mod_two_pow]
      simp [lt]
    have lt : (m % 8192).log2 < 13 := (Nat.log2_lt pos).mpr (Nat.mod_lt _ (by decide))
    refine ofMask?_top _ ((low _ lt).trans (Nat.testBit_log2 pos)) fun j gt small => ?_
    rw [low j small]
    exact Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Nat.lt_log2_self) (Nat.pow_le_pow_right (by decide) gt))

private theorem
  masked_toNat
    (mask : Nat)
  :
    (mask.toUInt16 &&& 0x1FFF).toNat = mask % 8192
  :=
    by
    rw [
      UInt16.toNat_and,
      Nat.toUInt16_eq,
      UInt16.toNat_ofNat',
      show (0x1FFF : UInt16).toNat = 2 ^ 13 - 1 from rfl,
      Nat.and_two_pow_sub_one_eq_mod,
      Nat.mod_mod_of_dvd _ (by decide)
    ]

theorem
  masked_eq_zero_iff
    {mask : Nat}
  :
    mask.toUInt16 &&& 0x1FFF = 0 ↔ mask % 8192 = 0
  :=
    by
    rw [← UInt16.toNat_inj, masked_toNat]
    rfl

/-- `ofMask?` by the highest set bit of a sixteen-bit word. -/
private def
  ofMaskBits
    (mask : Nat)
  :
    Option Rank
  :=
    let m := mask.toUInt16 &&& 0x1FFF
    if zero : m = 0 then none
    else some (ofFin ⟨m.log2.toNat, by
      have pos : m.toNat ≠ 0 := fun eq => zero (UInt16.toNat_inj.mp (eq.trans UInt16.toNat_zero.symm))
      exact (Nat.log2_lt pos).mpr (by
        rw [masked_toNat]
        exact Nat.mod_lt _ (by decide))⟩)

@[csimp]
theorem
  ofMask?_eq_ofMaskBits
  :
    @ofMask? = @ofMaskBits
  :=
    by
    funext mask
    unfold ofMaskBits
    dsimp only
    split
    · next zero => exact ofMask?_eq_none (masked_eq_zero_iff.mp zero)
    · next nonzero =>
      have pos : mask % 8192 ≠ 0 := mt masked_eq_zero_iff.mpr nonzero
      rw [ofMask?_eq_log2 pos]
      congr 3
      exact (congrArg Nat.log2 (masked_toNat mask)).symm

/-- The rank of a mask's top bit, for masks below `2 ^ 13`. -/
def
  ofTop
    (m : Nat)
  :
    Rank
  :=
    ofFin ⟨min m.log2 12, by omega⟩

theorem
  toFin_ofTop
    {m  : Nat}
    (lt : m < 8192)
  :
    (ofTop m).toFin.val = m.log2
  :=
    by
    rw [ofTop, toFin_ofFin]
    rcases Nat.eq_zero_or_pos m with zero | pos
    · subst zero
      rfl
    · have := (Nat.log2_lt (Nat.pos_iff_ne_zero.mp pos)).mpr (show m < 2 ^ 13 from lt)
      exact Nat.min_eq_left (by omega)

theorem
  ofMask?_eq_ite
    (m : Nat)
  :
    ofMask? m = if m % 8192 = 0 then none else some (ofTop (m % 8192))
  :=
    by
    split
    · next zero => exact ofMask?_eq_none zero
    · next pos =>
      rw [ofMask?_eq_log2 pos, ofTop]
      have := (Nat.log2_lt pos).mpr (show m % 8192 < 2 ^ 13 from Nat.mod_lt _ (by decide))
      congr 3
      exact (Nat.min_eq_left (by omega)).symm

end Rank
end Nlhe
