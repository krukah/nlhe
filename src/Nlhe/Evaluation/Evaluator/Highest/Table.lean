import Nlhe.Evaluation.Evaluator.Highest
import Nlhe.Evaluation.Evaluator.Highest.Bits

namespace Nlhe

namespace Evaluator

/-- `highest` of every 13-bit mask for one to four kickers, built once at startup. -/
private def
  highestTable
  :
    Array Nat
  :=
    Array.ofFn (n := 4 * 8192) fun i => highestBits (i.val % 8192) (i.val / 8192 + 1)

private theorem
  size_highestTable
  :
    highestTable.size = 4 * 8192
  :=
    Array.size_ofFn

private theorem
  getElem_highestTable
    (i  : Nat)
    (lt : i < highestTable.size)
  :
    highestTable[i] = highestBits (i % 8192) (i / 8192 + 1)
  :=
    Array.getElem_ofFn ..

/-- `highest` by one lookup where the table covers it. -/
private def
  highestTab
    (mask : Nat)
    (n    : Nat)
  :
    Nat
  :=
    if small : mask < 8192 ∧ 1 ≤ n ∧ n ≤ 4 then
      highestTable[(n - 1) * 8192 + mask]'(by
        rw [size_highestTable]
        omega)
    else highestBits mask n

@[csimp]
theorem
  highest_eq_highestTab
  :
    @highest = @highestTab
  :=
    by
    rw [highest_eq_highestBits]
    funext mask n
    unfold highestTab
    split
    · next small =>
      rw [getElem_highestTable]
      congr 1 <;> omega
    · rfl

end Evaluator
end Nlhe
