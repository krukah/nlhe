import Nlhe.Evaluation.Strength

namespace Nlhe

namespace Strength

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

end Strength
end Nlhe
