import Mccfr.Compute.Lists
import Mccfr.Regret.Current
namespace Compute

variable
  {E    : Type}
  {X    : Type*}
  [Fintype X]
  {list : List E}
  {code : X → E}

/-- The rational positive part, cast, is the real one. -/
theorem
  cast_positive
    (value : Rat)
  :
    ((positive value : Rat) : ℝ) = (value : ℝ)⁺
  :=
    by
    rw [positive]
    split_ifs with semipos
    · exact (posPart_eq_self.mpr (Rat.cast_nonneg.mpr semipos)).symm
    · rw [
        posPart_eq_zero.mpr (Rat.cast_nonpos.mpr (le_of_not_ge semipos)),
        Rat.cast_zero
      ]

/-- Total positive regret, cast, is the total positive part of the cast regret. -/
theorem
  cast_sum_positive
    (lists  : Lists list code)
    (regret : E → Rat)
  :
    ((sum list fun e => positive (regret e) : Rat) : ℝ) = ∑ x, (fun x => (regret (code x) : ℝ))⁺ x
  :=
    by
    rw [cast_sum lists]
    simp only [
      cast_positive,
      Pi.posPart_apply
    ]

/-- Total positive regret vanishes exactly when the cast regret has no positive part. -/
theorem
  sum_positive_eq_zero_iff
    (lists  : Lists list code)
    (regret : E → Rat)
  :
    sum list (fun e => positive (regret e)) = 0 ↔ (fun x => (regret (code x) : ℝ))⁺ = 0
  :=
    by
    rw [
      ← Fintype.sum_eq_zero_iff_of_nonneg (posPart_nonneg _),
      ← cast_sum_positive lists,
        Rat.cast_eq_zero
    ]

/-- Rational regret matching, cast, is regret matching on the cast regret. -/
theorem
  cast_matching
    [Nonempty X]
    (lists  : Lists list code)
    (regret : E → Rat)
    (x      : X)
  :
    ((matching list regret (code x) : Rat) : ℝ) =
    (Regret.current fun x => (regret (code x) : ℝ)).density x
  :=
    by
    have dies := sum_positive_eq_zero_iff lists regret
    rw [
      matching,
      Regret.current
    ]
    by_cases nonzero : (fun x => (regret (code x) : ℝ))⁺ ≠ 0
    · rw [
        dite_eq_left nonzero,
        ite_eq_right (dies.not.mpr nonzero),
        Rat.cast_div,
        cast_sum_positive lists,
        cast_positive,
        Simplex.normalize,
        Simplex.density_mk,
        Pi.posPart_apply
      ]
      exact div_eq_inv_mul _ _
    · rw [
        dite_eq_right nonzero,
        ite_eq_left (dies.mpr (not_not.mp nonzero)),
        Simplex.density_uniform,
        Rat.cast_div,
        Rat.cast_one,
        Rat.cast_natCast,
        length_eq_card lists,
        one_div
      ]

end Compute
