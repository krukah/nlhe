import Nlhe.Evaluation.Strength
import Nlhe.Evaluation.Strength.Key

namespace Nlhe

namespace Strength

/-- Ordered as their keys. -/
instance
  :
    LinearOrder Strength
  :=
    LinearOrder.lift' key key_injective

theorem
  le_iff
    {a : Strength}
    {b : Strength}
  :
    a ≤ b ↔ a.key ≤ b.key
  :=
    Iff.rfl

theorem
  lt_iff
    {a : Strength}
    {b : Strength}
  :
    a < b ↔ a.key < b.key
  :=
    Iff.rfl

end Strength
end Nlhe
