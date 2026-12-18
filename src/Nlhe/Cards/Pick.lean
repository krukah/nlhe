import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Cards
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Count
import Nlhe.Cards.Hand.Of
import Nlhe.Cards.Hand.Ops
import Mathlib.Data.List.Perm.Basic

namespace Nlhe

/-! The order a few cards were dealt in, against the order of their bytes, as a Lehmer code:
position `i` of `n` counts the later cards below it, weighted by `(n - 1 - i)!`. -/

namespace Lehmer

/-- The Lehmer code of a sequence of cards. -/
def
  code
  :
    List Card → Nat
  | [] => 0
  | c :: rest => rest.countP (· < c) * rest.length.factorial + code rest

theorem
  code_lt
    (l : List Card)
  :
    code l < l.length.factorial
  :=
    by
    induction l with
    | nil => simp [code]
    | cons c rest ih =>
      have le : rest.countP (· < c) ≤ rest.length := List.countP_le_length
      have lt : code (c :: rest) < (rest.countP (· < c) + 1) * rest.length.factorial := by
        simp only [code]
        rw [Nat.succ_mul]
        omega
      calc code (c :: rest) < (rest.countP (· < c) + 1) * rest.length.factorial := lt
        _ ≤ (rest.length + 1) * rest.length.factorial := Nat.mul_le_mul_right _ (by omega)
        _ = (c :: rest).length.factorial := by simp [Nat.factorial_succ]

/-- Reads `n` cards off ascending `s` in the order `code` names. -/
def
  pick
  :
    Nat → List Card → Nat → List Card
  | 0, _, _ => []
  | n + 1, s, code =>
    let k := code / n.factorial
    match s[k]? with
    | some c => c :: pick n (s.eraseIdx k) (code % n.factorial)
    | none => []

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
