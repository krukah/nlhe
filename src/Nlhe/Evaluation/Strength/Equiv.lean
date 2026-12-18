import Nlhe.Evaluation.Strength

namespace Nlhe

namespace Strength

/-- A strength is its category and kickers. -/
def
  equivProd
  :
    Strength ≃ Ranking × Kickers
  where
    toFun s := (s.value, s.kicks)
    invFun x := mk x.1 x.2
    left_inv := mk_value_kicks
    right_inv x := by simp

end Strength
end Nlhe
