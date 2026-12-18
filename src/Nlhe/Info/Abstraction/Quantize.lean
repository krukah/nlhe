import Nlhe.Info.Abstraction

namespace Nlhe

namespace Abstraction

/-- Top river bucket: the engine's `Abstraction::N`. -/
def
  top
  :
    Nat
  :=
    Street.rive.nAbstractions - 1

/-- The river bucket nearest an equity in `[0, 1]`: the engine's `quantize`. -/
def
  quantize
    (p : ℚ)
  :
    Fin Street.rive.nAbstractions
  :=
    ⟨min (round (p * top)).toNat top, Nat.lt_of_le_of_lt (min_le_right _ _) (by decide)⟩

/-- The equity a river bucket stands for: the engine's `floatize`. -/
def
  floatize
    (q : Fin Street.rive.nAbstractions)
  :
    ℚ
  :=
    q.val / top

/-- The river bucket of an equity: the engine's `Abstraction::from(Probability)`. -/
def
  ofEquity
    (p : ℚ)
  :
    Abstraction
  :=
    mk .rive (quantize p)

/-- The equity a bucket's index stands for, read on the river grid: the engine's
`Probability::from(abstraction)`. -/
def
  equity
    (a : Abstraction)
  :
    ℚ
  :=
    a.index.val / top

/-- Every river bucket is the quantum of its own equity. -/
theorem
  quantize_floatize
    (q : Fin Street.rive.nAbstractions)
  :
    quantize (floatize q) = q
  :=
    by
    have pos : (top : ℚ) ≠ 0 := by simp [top, Street.nAbstractions]
    have le : q.val ≤ top := by
      have := q.isLt
      simp only [top, Street.nAbstractions] at this ⊢
      omega
    apply Fin.ext
    simp only [
      quantize,
      floatize,
      div_mul_cancel₀ _ pos,
      round_natCast,
      Int.toNat_natCast
    ]
    exact min_eq_left le

end Abstraction
end Nlhe
