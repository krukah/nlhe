import Nlhe.Info.Abstraction

namespace Nlhe

namespace Abstraction

/-- The `u16`: the engine's `u16::from(abstraction)`. -/
def
  toUInt16
    (a : Abstraction)
  :
    UInt16
  :=
    a.bits

/-- The engine's `Abstraction::from(u16)`, checking the street and index it decodes to. -/
def
  ofUInt16?
    (bits : UInt16)
  :
    Option Abstraction
  :=
    let s := Street.ofIndex (bits.toNat / 256)
    if h : bits.toNat / 256 ≤ 3 ∧ bits.toNat % 256 < s.nAbstractions then some (mk s ⟨_, h.2⟩) else none

@[simp]
theorem
  mk_street_index
    (a : Abstraction)
  :
    mk a.street a.index = a
  :=
    ext (street_mk _ _) (val_index_mk _ _)

theorem
  bits_div_le
    (a : Abstraction)
  :
    a.bits.toNat / 256 ≤ 3
  :=
    by
    obtain ⟨s, i, lt, -, -, eq⟩ := a.decode
    have := s.toNat_le
    have := s.nAbstractions_le
    omega

theorem
  ofUInt16?_toUInt16
    (a : Abstraction)
  :
    ofUInt16? a.toUInt16 = some a
  :=
    by
    rw [ofUInt16?, toUInt16]
    split
    · exact congrArg some (mk_street_index a)
    · rename_i unfit
      exact absurd ⟨a.bits_div_le, a.index.isLt⟩ unfit

end Abstraction
end Nlhe
