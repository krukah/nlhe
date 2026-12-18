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

end Lehmer

end Nlhe
