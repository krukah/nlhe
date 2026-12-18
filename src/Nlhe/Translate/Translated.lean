import Nlhe.Translate.Lattice

namespace Nlhe

/-- The engine's `Translated<P, F>`: a lattice payload, or the caller's off-grid value handed
back by a policy that declines to snap. -/
inductive
  Translated
    (P : Type)
    (F : Type)
  where
  | snap (payload : P)
  | free (value : F)
  deriving DecidableEq, Repr

end Nlhe
