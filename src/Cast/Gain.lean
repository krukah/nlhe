import Mccfr.Compute.Lists
import Mccfr.Regret.Gain
namespace Compute

variable
  {E    : Type}
  {X    : Type*}
  [Fintype X]
  {list : List E}
  {code : X → E}

/-- A rational gain, cast, is the gain of the cast values under the cast policy. -/
theorem
  cast_gain
    (lists   : Lists list code)
    (policy  : Simplex X)
    (plan    : E → Rat)
    (values  : E → Rat)
    (weights : Weights X)
    (plays   : ∀ x, (plan   (code x) : ℝ) = policy.density x)
    (worth   : ∀ x, (values (code x) : ℝ) = weights x)
    (x       : X)
  :
    ((gain list plan values (code x) : Rat) : ℝ) = Regret.gain policy weights x
  :=
    by
    rw [
      gain,
      Regret.gain_apply,
      Rat.cast_sub,
      cast_sum lists,
      worth,
      dotProduct
    ]
    simp only [
      Rat.cast_mul,
      plays,
      worth
    ]

end Compute
