import Nlhe.Cards.Pick

namespace Nlhe

namespace Lehmer

private theorem
  countP_take_getElem
    {s      : List Card}
    (sorted : s.Pairwise (· < ·))
    {k      : Nat}
    (lt     : k < s.length)
  :
    (s.take k).countP (· < s[k]) = k
  :=
    by
    rw [List.countP_eq_length.mpr, List.length_take, min_eq_left lt.le]
    intro x held
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem held
    rw [List.length_take] at hj
    simpa [List.getElem_take] using List.pairwise_iff_getElem.mp sorted j k (by omega) lt (by omega)

private theorem
  countP_drop_getElem
    {s      : List Card}
    (sorted : s.Pairwise (· < ·))
    {k      : Nat}
    (lt     : k < s.length)
  :
    (s.drop (k + 1)).countP (· < s[k]) = 0
  :=
    by
    rw [List.countP_eq_zero]
    intro x held below
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem held
    rw [List.length_drop] at hj
    have := List.pairwise_iff_getElem.mp sorted k (k + 1 + j) lt (by omega) (by omega)
    simp only [List.getElem_drop, decide_eq_true_eq] at below
    exact absurd (lt_trans this below) (lt_irrefl _)

/-- In an ascending list, the cards below the `k`-th are the `k` before it. -/
private theorem
  countP_eraseIdx
    {s      : List Card}
    (sorted : s.Pairwise (· < ·))
    {k      : Nat}
    (lt     : k < s.length)
  :
    (s.eraseIdx k).countP (· < s[k]) = k
  :=
    by
    rw [
      List.eraseIdx_eq_take_drop_succ,
      List.countP_append,
      countP_take_getElem sorted lt,
      countP_drop_getElem sorted lt,
      Nat.add_zero
    ]

/-- The leading digit of a code below `(n + 1)!` indexes one of `n + 1` cards. -/
private theorem
  div_lt_length
    {s     : List Card}
    {n     : Nat}
    (h     : s.length = n + 1)
    {code  : Nat}
    (small : code < (n + 1).factorial)
  :
    code / n.factorial < s.length
  :=
    by
    rw [h, Nat.div_lt_iff_lt_mul (Nat.factorial_pos _)]
    rwa [Nat.factorial_succ] at small

private theorem
  length_eraseIdx_div
    {s     : List Card}
    {n     : Nat}
    (h     : s.length = n + 1)
    {code  : Nat}
    (small : code < (n + 1).factorial)
  :
    (s.eraseIdx (code / n.factorial)).length = n
  :=
    by
    rw [List.length_eraseIdx_of_lt (div_lt_length h small), h]
    rfl

/-- Every code below `n!` picks an ordering of the `n` cards. -/
theorem
  perm_pick
    {s     : List Card}
    {code  : Nat}
    (small : code < s.length.factorial)
  :
    (pick s.length s code).Perm s
  :=
    by
    induction h : s.length generalizing s code with
    | zero => simp_all [pick]
    | succ n ih =>
      rw [h] at small
      have lt := div_lt_length h small
      have len := length_eraseIdx_div h small
      simp only [pick, List.getElem?_eq_getElem lt]
      refine List.Perm.trans (List.Perm.cons _ (ih ?_ len)) (List.getElem_cons_eraseIdx_perm lt)
      rw [len]
      exact Nat.mod_lt _ (Nat.factorial_pos _)

/-- Every code below `n!` is the code of the ordering it picks. -/
theorem
  code_pick
    {s      : List Card}
    (sorted : s.Pairwise (· < ·))
    {code   : Nat}
    (small  : code < s.length.factorial)
  :
    Lehmer.code (pick s.length s code) = code
  :=
    by
    induction h : s.length generalizing s code with
    | zero => simp_all [pick, Lehmer.code]
    | succ n ih =>
      rw [h] at small
      have lt := div_lt_length h small
      have len := length_eraseIdx_div h small
      have mod : code % n.factorial < (s.eraseIdx (code / n.factorial)).length.factorial := by
        rw [len]
        exact Nat.mod_lt _ (Nat.factorial_pos _)
      have rest := perm_pick mod
      rw [len] at rest
      simp only [pick, List.getElem?_eq_getElem lt, Lehmer.code]
      rw [
        rest.length_eq,
        len,
        rest.countP_eq,
        countP_eraseIdx sorted lt,
        ih (sorted.sublist (List.eraseIdx_sublist _ _)) mod len
      ]
      exact Nat.div_add_mod' code n.factorial

end Lehmer
end Nlhe
