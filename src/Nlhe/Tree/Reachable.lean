import Nlhe.Tree.Rules

universe u v w

namespace Nlhe

/-- States reached from `start` by moves. -/
inductive
  Rules.Reachable
    {σ     : Type u}
    [Rules.{u, v} σ]
    (start : σ)
  :
    σ → Prop
  | refl : Rules.Reachable start start
  | step {s : σ} (m : Rules.Move s) : Rules.Reachable start s → Rules.Reachable start (Rules.step s m)

end Nlhe
