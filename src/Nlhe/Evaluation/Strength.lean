import Nlhe.Evaluation.Ranking
import Nlhe.Evaluation.Kickers

namespace Nlhe

/-- A fully evaluated hand: category, then kickers. -/
structure Strength where
  value : Ranking
  kicks : Kickers
  deriving DecidableEq, Repr, Inhabited

namespace Strength

/-- Strength as one number: a stronger hand has a larger key, and the order on hands is the
order on keys. -/
def key (s : Strength) : Nat := s.value.key * 8192 + s.kicks.mask.toNat

instance : Ord Strength := ⟨fun a b => compare a.key b.key⟩

instance : LT Strength := ltOfOrd

instance : LE Strength := leOfOrd

end Strength
end Nlhe
