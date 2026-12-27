import Style
namespace Nlhe

theorem
  exists_least
    (p : Nat → Prop)
  :
    ∀ m, p m → ∃ k, p k ∧ ∀ j, p j → k ≤ j
  :=
    by
    intro m
    induction m using Nat.strongRecOn with
    | _ m ih =>
      intro holds
      rcases Classical.em (∃ j, j < m ∧ p j) with ⟨j, lt, satisfies⟩ | none
      · exact ih j lt satisfies
      · exact ⟨m, holds, fun j satisfies => Nat.le_of_not_lt fun lt => none ⟨j, lt, satisfies⟩⟩

theorem
  exists_least'
    {p : Nat → Prop}
    (h : ∃ k, p k)
  :
    ∃ k, p k ∧ ∀ j, p j → k ≤ j
  :=
    let ⟨m, holds⟩ := h
    exists_least p m holds

open Classical in
/-- The least number satisfying `p`, or zero when none does. A measure, not a program. -/
noncomputable def least (p : Nat → Prop) : Nat := if h : ∃ k, p k then Classical.choose (exists_least' h) else 0

theorem
  least_spec
    {p : Nat → Prop}
    (h : ∃ k, p k)
  :
    p (least p)
  :=
    by
    simp only [least, h, ↓reduceDIte]
    exact (Classical.choose_spec (exists_least' h)).1

theorem
  least_le
    {p : Nat → Prop}
    {k : Nat}
    (h : p k)
  :
    least p ≤ k
  :=
    by
    have ex : ∃ k, p k := ⟨k, h⟩
    simp only [least, ex, ↓reduceDIte]
    exact (Classical.choose_spec (exists_least' ex)).2 k h

/-- Every residue is reached from any starting point. -/
theorem
  reach
    (n     : Nat)
    (a     : Nat)
    (j     : Nat)
    (lt    : j < n)
  :
    ∃ k, (a + k) % n = j
  :=
    by
    refine ⟨j + (n - a % n), ?_⟩
    have := Nat.mod_lt a (Nat.lt_of_le_of_lt (Nat.zero_le _) lt)
    have := Nat.mod_add_div a n
    have : n * (a / n + 1) = n * (a / n) + n := Nat.mul_succ _ _
    have : a + (j + (n - a % n)) = j + n * (a / n + 1) := by omega
    rw [this, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt lt]

end Nlhe
