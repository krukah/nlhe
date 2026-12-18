import Nlhe.Evaluation.Strength
import Nlhe.Evaluation.Strength.Key

namespace Nlhe

namespace Strength

instance
  :
    DecidableEq Strength
  :=
    fun a b => decidable_of_iff (a.key = b.key) key_injective.eq_iff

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
