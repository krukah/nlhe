import Mccfr.Compute.Lists
import Mccfr.Regret.InstantaneousRegret
namespace Compute

variable
  {E    : Type}
  {X    : Type*}
  [Fintype X]
  {list : List E}
  {code : X → E}

/-- A rational instantaneous regret, cast, is the instantaneous regret of the cast values under the cast policy. -/
theorem
  cast_instantaneousRegret
    (lists   : Lists list code)
    (policy  : Simplex X)
    (plan    : E → ℚ)
    (values  : E → ℚ)
    (weights : Weights X)
    (plays   : ∀ x, (plan   (code x) : ℝ) = policy.density x)
    (worth   : ∀ x, (values (code x) : ℝ) = weights x)
    (x       : X)
  :
    ((instantaneousRegret list plan values (code x) : ℚ) : ℝ) = Regret.instantaneousRegret policy weights x
  :=
    by
    simp [
      instantaneousRegret,
      Regret.instantaneousRegret_apply,
      cast_sum lists,
      dotProduct,
      plays,
      worth
    ]

end Compute
