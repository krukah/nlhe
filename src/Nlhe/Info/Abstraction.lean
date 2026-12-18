import Mathlib.Algebra.Order.Round
import Mathlib.Data.Rat.Floor
import Mathlib.Logic.Equiv.Defs
import Nlhe.Cards.Street

namespace Nlhe

/-- The engine's `Abstraction`: an info set's secret half, a bucket on a street, as one `u16`, the
street in the high byte and the bucket's index in the low. Its model is a street and an index
below that street's bucket count. -/
structure
  Abstraction
  where
    ofBits ::
    bits          : UInt16
    private valid : ∃ s : Street, ∃ i < s.nAbstractions, bits.toNat = s.toNat * 256 + i

namespace Abstraction

/-- The engine's `Abstraction::from((street, index))`. -/
def
  mk
    (s : Street)
    (i : Fin s.nAbstractions)
  :
    Abstraction
  :=
    ⟨UInt16.ofNat (s.toNat * 256 + i.val), s, i.val, i.isLt, by
      have := s.toNat_le
      have := s.nAbstractions_le
      have := i.isLt
      simp only [UInt16.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)⟩

def
  street
    (a : Abstraction)
  :
    Street
  :=
    .ofIndex (a.bits.toNat / 256)

private def
  slot
    (a : Abstraction)
  :
    Nat
  :=
    a.bits.toNat % 256

theorem
  decode
    (a : Abstraction)
  :
    ∃ s : Street, ∃ i < s.nAbstractions, a.street = s ∧ a.slot = i ∧ a.bits.toNat = s.toNat * 256 + i
  :=
    by
    obtain ⟨s, i, lt, eq⟩ := a.valid
    have := s.nAbstractions_le
    refine ⟨s, i, lt, ?_, ?_, eq⟩
    · rw [street, eq, show (s.toNat * 256 + i) / 256 = s.toNat by omega, Street.ofIndex_toNat]
    · rw [slot, eq]
      omega

private theorem
  slot_lt
    (a : Abstraction)
  :
    a.slot < a.street.nAbstractions
  :=
    by
    obtain ⟨s, i, lt, hs, hi, -⟩ := a.decode
    rw [hs, hi]
    exact lt

/-- The bucket's index on its street: the engine's `index()`, bounded by the street's count. -/
def
  index
    (a : Abstraction)
  :
    Fin a.street.nAbstractions
  :=
    ⟨a.slot, a.slot_lt⟩

@[simp]
theorem
  street_mk
    (s : Street)
    (i : Fin s.nAbstractions)
  :
    (mk s i).street = s
  :=
    by
    obtain ⟨t, j, lt, hs, hi, eq⟩ := (mk s i).decode
    have := t.nAbstractions_le
    have := s.nAbstractions_le
    have := i.isLt
    have := s.toNat_le
    have bits : (mk s i).bits.toNat = s.toNat * 256 + i.val := by
      simp only [mk, UInt16.toNat_ofNat']
      exact Nat.mod_eq_of_lt (by omega)
    rw [hs]
    exact Street.toNat_injective (by omega)

@[simp]
theorem
  val_index_mk
    (s : Street)
    (i : Fin s.nAbstractions)
  :
    (mk s i).index.val = i.val
  :=
    by
    have := s.nAbstractions_le
    have := i.isLt
    have := s.toNat_le
    simp only [index, slot, mk, UInt16.toNat_ofNat']
    rw [Nat.mod_eq_of_lt (show s.toNat * 256 + i.val < 2 ^ 16 by omega)]
    omega

theorem
  ext
    {a      : Abstraction}
    {b      : Abstraction}
    (street : a.street = b.street)
    (index  : a.index.val = b.index.val)
  :
    a = b
  :=
    by
    obtain ⟨s, i, -, hs, hi, ea⟩ := a.decode
    obtain ⟨t, j, -, ht, hj, eb⟩ := b.decode
    have hi' : a.index.val = i := hi
    have hj' : b.index.val = j := hj
    obtain ⟨_, _⟩ := a
    obtain ⟨_, _⟩ := b
    simp only [ofBits.injEq]
    apply UInt16.toNat_inj.mp
    simp_all

instance
  :
    DecidableEq Abstraction
  :=
    fun a b =>
      decidable_of_iff (a.bits = b.bits) ⟨fun h => by
        obtain ⟨_, _⟩ := a
        obtain ⟨_, _⟩ := b
        simp only at h
        subst h
        rfl, fun h => h ▸ rfl⟩

instance
  :
    ToString Abstraction
  where
    toString a :=
      let hex := String.ofList (Nat.toDigits 16 a.index.val)
      s!"{a.street.symbol}::{if hex.length < 2 then "0" ++ hex else hex}"

instance
  :
    Repr Abstraction
  :=
    ⟨fun a _ => toString a⟩

end Abstraction
end Nlhe
