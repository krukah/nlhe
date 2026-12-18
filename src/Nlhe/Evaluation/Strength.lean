import Nlhe.Evaluation.Ranking
import Nlhe.Evaluation.Kickers
import Mathlib.Order.Basic

namespace Nlhe

/-- A fully evaluated hand, category then kickers, as one word: the category's key above a
13-bit kicker mask, so comparing words compares hands. The engine's `Strength` holds the pair;
its derived order is the order on these words. -/
structure
  Strength
  where
    private ofWord ::
    private word  : UInt32
    private valid : ∃ v : Ranking, ∃ k : Kickers, word.toNat = v.key * 8192 + k.toNat

namespace Strength

private theorem
  encode_lt
    (v : Ranking)
    (k : Kickers)
  :
    v.key * 8192 + k.toNat < 2 ^ 32
  :=
    by
    have := v.key_lt
    have := k.toNat_lt
    omega

/-- The engine's `Strength::from((value, kicks))`. -/
def
  mk
    (value : Ranking)
    (kicks : Kickers)
  :
    Strength
  :=
    ⟨(value.key * 8192 + kicks.toNat).toUInt32, value, kicks, by
      rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', Nat.mod_eq_of_lt (encode_lt value kicks)]⟩

/-- Strength as one number: a stronger hand has a larger key. -/
def
  key
    (s : Strength)
  :
    Nat
  :=
    s.word.toNat

/-- The category: the engine's `strength.ranking()`. -/
def
  value
    (s : Strength)
  :
    Ranking
  :=
    Ranking.ofKey (s.key / 8192)

/-- The tie-breakers: the engine's `strength.kicks()`. -/
def
  kicks
    (s : Strength)
  :
    Kickers
  :=
    .ofNat (s.key % 8192)

@[simp]
theorem
  key_mk
    (value : Ranking)
    (kicks : Kickers)
  :
    (mk value kicks).key = value.key * 8192 + kicks.toNat
  :=
    by
    rw [key, mk]
    simp only [Nat.toUInt32_eq, UInt32.toNat_ofNat']
    exact Nat.mod_eq_of_lt (encode_lt value kicks)

@[simp]
theorem
  value_mk
    (value : Ranking)
    (kicks : Kickers)
  :
    (mk value kicks).value = value
  :=
    by
    have := kicks.toNat_lt
    rw [Strength.value, key_mk, show (value.key * 8192 + kicks.toNat) / 8192 = value.key by omega, Ranking.ofKey_key]

@[simp]
theorem
  kicks_mk
    (value : Ranking)
    (kicks : Kickers)
  :
    (mk value kicks).kicks = kicks
  :=
    by
    have := kicks.toNat_lt
    rw [
      Strength.kicks,
      key_mk,
      show (value.key * 8192 + kicks.toNat) % 8192 = kicks.toNat by omega,
      Kickers.ofNat_toNat
    ]

@[simp]
theorem
  mk_value_kicks
    (s : Strength)
  :
    mk s.value s.kicks = s
  :=
    by
    obtain ⟨w, v, k, eq⟩ := s
    have same : (⟨w, v, k, eq⟩ : Strength) = mk v k := by
      have words : w = (mk v k).word := UInt32.toNat_inj.mp (eq.trans (key_mk v k).symm)
      subst words
      rfl
    rw [same, value_mk, kicks_mk]

/-- The strength with a given key, for a key some strength has. -/
def
  ofKey
    (k     : Nat)
    (valid : ∃ s : Strength, s.key = k)
  :
    Strength
  :=
    ⟨k.toUInt32, by
      obtain ⟨s, rfl⟩ := valid
      obtain ⟨w, v, kk, eq⟩ := s
      exact ⟨v, kk, by rw [
        Nat.toUInt32_eq,
        UInt32.toNat_ofNat',
        key,
        Nat.mod_eq_of_lt w.toNat_lt,
        eq
      ]⟩⟩

theorem
  key_ofKey
    (k     : Nat)
    (valid : ∃ s : Strength, s.key = k)
  :
    (ofKey k valid).key = k
  :=
    by
    obtain ⟨s, rfl⟩ := valid
    change (s.key.toUInt32).toNat = s.key
    rw [Nat.toUInt32_eq, UInt32.toNat_ofNat', key, Nat.mod_eq_of_lt s.word.toNat_lt]

theorem
  key_injective
  :
    Function.Injective key
  :=
    fun a b same => by
      rw [
        ← mk_value_kicks a,
        ← mk_value_kicks b,
        Strength.value,
        Strength.kicks,
        Strength.value,
        Strength.kicks,
        same
      ]

@[ext]
theorem
  ext
    {a     : Strength}
    {b     : Strength}
    (value : a.value = b.value)
    (kicks : a.kicks = b.kicks)
  :
    a = b
  :=
    by
    rw [← mk_value_kicks a, ← mk_value_kicks b, value, kicks]

/-- A strength is its category and kickers. -/
def
  equivProd
  :
    Strength ≃ Ranking × Kickers
  where
    toFun s := (s.value, s.kicks)
    invFun x := mk x.1 x.2
    left_inv := mk_value_kicks
    right_inv x := by simp

instance
  :
    DecidableEq Strength
  :=
    fun a b => decidable_of_iff (a.key = b.key) key_injective.eq_iff

/-- Ordered as their keys. -/
instance
  :
    LinearOrder Strength
  :=
    LinearOrder.lift' key key_injective

theorem
  le_iff
    {a : Strength}
    {b : Strength}
  :
    a ≤ b ↔ a.key ≤ b.key
  :=
    Iff.rfl

theorem
  lt_iff
    {a : Strength}
    {b : Strength}
  :
    a < b ↔ a.key < b.key
  :=
    Iff.rfl

instance
  :
    Inhabited Strength
  :=
    ⟨mk default .empty⟩

instance
  :
    Repr Strength
  :=
    ⟨fun s _ => s!"Strength.mk ({repr s.value}) ({repr s.kicks})"⟩

end Strength
end Nlhe
