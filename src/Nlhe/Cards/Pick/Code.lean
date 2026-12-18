import Nlhe.Cards.Pick

namespace Nlhe

namespace Lehmer

/-- No card above `a` is below it. -/
private theorem
  countP_lt_eq_zero
    {a     : Card}
    {t     : List Card}
    (above : ∀ x ∈ t, a < x)
  :
    t.countP (· < a) = 0
  :=
    List.countP_eq_zero.mpr fun x held => by simpa using (above x held).le.not_gt

/-- In an ascending list, the cards below `c` sit before it. -/
private theorem
  getElem?_countP
    {s      : List Card}
    (sorted : s.Pairwise (· < ·))
    {c      : Card}
    (mem    : c ∈ s)
  :
    s[s.countP (· < c)]? = some c ∧ s.eraseIdx (s.countP (· < c)) = s.erase c
  :=
    by
    induction s with
    | nil => simp at mem
    | cons a t ih =>
      rw [List.pairwise_cons] at sorted
      by_cases same : a = c
      · subst same
        simp [countP_lt_eq_zero sorted.1]
      · have held : c ∈ t := (List.mem_cons.mp mem).resolve_left (Ne.symm same)
        have below : a < c := sorted.1 c held
        obtain ⟨get, erase⟩ := ih sorted.2 held
        simp only [
          List.countP_cons,
          below,
          decide_true,
          ↓reduceIte,
          List.getElem?_cons_succ,
          get,
          List.eraseIdx_cons_succ,
          erase,
          true_and
        ]
        rw [List.erase_cons_tail (by simpa using same)]

theorem
  code_cons_div
    (c    : Card)
    (rest : List Card)
  :
    code (c :: rest) / rest.length.factorial = rest.countP (· < c)
  :=
    by
    have small := code_lt rest
    rw [
      code,
      Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.factorial_pos _),
      Nat.div_eq_of_lt small,
      Nat.zero_add
    ]

theorem
  code_cons_mod
    (c    : Card)
    (rest : List Card)
  :
    code (c :: rest) % rest.length.factorial = code rest
  :=
    by
    rw [code, Nat.mul_add_mod_of_lt (code_lt rest)]

/-- Picking a sequence's code off its cards in ascending order gives the sequence back. -/
theorem
  pick_code
    {l      : List Card}
    {s      : List Card}
    (sorted : s.Pairwise (· < ·))
    (perm   : l.Perm s)
  :
    pick l.length s (code l) = l
  :=
    by
    induction l generalizing s with
    | nil => rfl
    | cons c rest ih =>
      have count : rest.countP (· < c) = s.countP (· < c) := by
        rw [← perm.countP_eq]
        simp
      obtain ⟨get, erase⟩ := getElem?_countP sorted (perm.subset List.mem_cons_self)
      simp only [
        List.length_cons,
        pick,
        code_cons_div,
        code_cons_mod,
        count,
        get,
        erase
      ]
      congr 1
      refine ih (sorted.sublist (List.erase_sublist)) ?_
      simpa using perm.erase c

end Lehmer
end Nlhe
