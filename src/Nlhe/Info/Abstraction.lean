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
    private ofBits ::
    private bits  : UInt16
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

private theorem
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

private theorem
  sigma_eq
    {s   : Street}
    {t   : Street}
    (h   : t = s)
    {v   : Nat}
    {p   : v < t.nAbstractions}
    {i   : Fin s.nAbstractions}
    (hv  : v = i.val)
  :
    (⟨t, ⟨v, p⟩⟩ : Σ s : Street, Fin s.nAbstractions) = ⟨s, i⟩
  :=
    by
    subst h hv
    rfl

/-- Buckets are a street and an index below its count. -/
def
  equivSigma
  :
    Abstraction ≃ Σ s : Street, Fin s.nAbstractions
  where
    toFun a := ⟨a.street, a.index⟩
    invFun x := mk x.1 x.2
    left_inv _ := ext (street_mk _ _) (val_index_mk _ _)
    right_inv := fun ⟨s, i⟩ => sigma_eq (street_mk s i) (val_index_mk s i)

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

/-- Top river bucket: the engine's `Abstraction::N`. -/
def
  top
  :
    Nat
  :=
    Street.rive.nAbstractions - 1

/-- The river bucket nearest an equity in `[0, 1]`: the engine's `quantize`. -/
def
  quantize
    (p : ℚ)
  :
    Fin Street.rive.nAbstractions
  :=
    ⟨min (round (p * top)).toNat top, Nat.lt_of_le_of_lt (min_le_right _ _) (by decide)⟩

/-- The equity a river bucket stands for: the engine's `floatize`. -/
def
  floatize
    (q : Fin Street.rive.nAbstractions)
  :
    ℚ
  :=
    q.val / top

/-- The river bucket of an equity: the engine's `Abstraction::from(Probability)`. -/
def
  ofEquity
    (p : ℚ)
  :
    Abstraction
  :=
    mk .rive (quantize p)

/-- The equity a bucket's index stands for, read on the river grid: the engine's
`Probability::from(abstraction)`. -/
def
  equity
    (a : Abstraction)
  :
    ℚ
  :=
    a.index.val / top

/-- Every river bucket is the quantum of its own equity. -/
theorem
  quantize_floatize
    (q : Fin Street.rive.nAbstractions)
  :
    quantize (floatize q) = q
  :=
    by
    have pos : (top : ℚ) ≠ 0 := by simp [top, Street.nAbstractions]
    have le : q.val ≤ top := by
      have := q.isLt
      simp only [top, Street.nAbstractions] at this ⊢
      omega
    apply Fin.ext
    simp only [
      quantize,
      floatize,
      div_mul_cancel₀ _ pos,
      round_natCast,
      Int.toNat_natCast
    ]
    exact min_eq_left le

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
