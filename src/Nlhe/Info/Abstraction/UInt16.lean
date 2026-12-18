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

theorem
  ofUInt16?_toUInt16
    (a : Abstraction)
  :
    ofUInt16? a.toUInt16 = some a
  :=
    by
    obtain ⟨s, i, lt, hs, hi, eq⟩ := a.decode
    have := s.toNat_le
    have := s.nAbstractions_le
    have street : a.bits.toNat / 256 = s.toNat := by omega
    have index : a.bits.toNat % 256 = i := by omega
    have fits :
        a.bits.toNat / 256 ≤ 3 ∧ a.bits.toNat % 256 < (Street.ofIndex (a.bits.toNat / 256)).nAbstractions := by
      rw [street, index, Street.ofIndex_toNat]
      exact ⟨s.toNat_le, lt⟩
    rw [ofUInt16?, toUInt16]
    split
    · congr 1
      apply ext
      · rw [street_mk, street, Street.ofIndex_toNat, hs]
      · exact val_index_mk _ _
    · contradiction

end Abstraction
end Nlhe
