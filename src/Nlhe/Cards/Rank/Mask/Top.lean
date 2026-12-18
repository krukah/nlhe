import Nlhe.Cards.Rank.Mask

namespace Nlhe

namespace Rank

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
