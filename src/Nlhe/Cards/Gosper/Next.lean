import Nlhe.Cards.Gosper
import Nlhe.Cards.Gosper.Step
import Nlhe.Cards.Gosper.Bounds
import Nlhe.Cards.Gosper.Ones
import Nlhe.Cards.Gosper.Least

namespace Nlhe.Gosper

open Bits

/-- The step is the next word with as many bits set: above `x`, as many ones, and nothing between. -/
theorem
  step_next
    (x     : Nat)
    (pos   : x ≠ 0)
    (small : x < 2 ^ 52)
  :
    x < step x ∧ step x < 2 ^ 64 ∧ ones 64 (step x) = ones 64 x ∧ ∀ y, x < y → y < step x → ones 64 y ≠ ones 64 x
  :=
    by
    obtain ⟨B, t, r, rfl⟩ := exists_run x pos
    rw [step_run (by omega)]
    exact ⟨step_gt B t r, step_lt small, step_ones small, step_least small⟩

end Nlhe.Gosper
