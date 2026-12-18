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
        have none : t.countP (· < a) = 0 :=
          List.countP_eq_zero.mpr fun x held => by simpa using (sorted.1 x held).le.not_gt
        simp [none]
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
      have small := code_lt rest
      have count : rest.countP (· < c) = s.countP (· < c) := by
        rw [← perm.countP_eq]
        simp
      obtain ⟨get, erase⟩ := getElem?_countP sorted (perm.subset List.mem_cons_self)
      have div : code (c :: rest) / rest.length.factorial = rest.countP (· < c) := by
        simp only [code]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.factorial_pos _), Nat.div_eq_of_lt small, Nat.zero_add]
      have mod : code (c :: rest) % rest.length.factorial = code rest := by
        simp only [code]
        rw [Nat.mul_add_mod_of_lt small]
      simp only [
        List.length_cons,
        pick,
        div,
        mod,
        count,
        get,
        erase
      ]
      congr 1
      refine ih (sorted.sublist (List.erase_sublist)) ?_
      simpa using perm.erase c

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
    rw [List.eraseIdx_eq_take_drop_succ, List.countP_append]
    have before : (s.take k).countP (· < s[k]) = k := by
      rw [List.countP_eq_length.mpr, List.length_take, min_eq_left lt.le]
      intro x held
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem held
      rw [List.length_take] at hj
      simpa [List.getElem_take] using List.pairwise_iff_getElem.mp sorted j k (by omega) lt (by omega)
    have after : (s.drop (k + 1)).countP (· < s[k]) = 0 := by
      rw [List.countP_eq_zero]
      intro x held below
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem held
      rw [List.length_drop] at hj
      have := List.pairwise_iff_getElem.mp sorted k (k + 1 + j) lt (by omega) (by omega)
      simp only [List.getElem_drop, decide_eq_true_eq] at below
      exact absurd (lt_trans this below) (lt_irrefl _)
    rw [before, after, Nat.add_zero]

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
      have lt : code / n.factorial < s.length := by
        rw [h, Nat.div_lt_iff_lt_mul (Nat.factorial_pos _)]
        rwa [Nat.factorial_succ] at small
      simp only [pick, List.getElem?_eq_getElem lt]
      refine List.Perm.trans (List.Perm.cons _ (ih ?_ ?_)) (List.getElem_cons_eraseIdx_perm lt)
      · rw [List.length_eraseIdx_of_lt lt, h]
        exact Nat.mod_lt _ (Nat.factorial_pos _)
      · rw [List.length_eraseIdx_of_lt lt, h]
        rfl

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
      have lt : code / n.factorial < s.length := by
        rw [h, Nat.div_lt_iff_lt_mul (Nat.factorial_pos _)]
        rwa [Nat.factorial_succ] at small
      have len : (s.eraseIdx (code / n.factorial)).length = n := by
        rw [List.length_eraseIdx_of_lt lt, h]
        rfl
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
