import Nlhe.Tree.Rules

universe u v w

namespace Nlhe

/-- A game every line of which ends: no infinite play from any state. -/
class
  Terminating
    (σ : Type u)
    [Rules.{u, v} σ]
  :
    Prop
  where
    wf : WellFounded fun (t s : σ) => ∃ m : Rules.Move s, t = Rules.step s m

end Nlhe
