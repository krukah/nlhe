import Nlhe.Info.Hindsight.Initiative
import Nlhe.Info.Hindsight.Verbatim

namespace Nlhe

/-- The engine's `Lookback`: how much of the betting before this street an info set keeps. A
value passed down, not a process global. -/
inductive
  Lookback
  where
  /-- The current street's edges only. -/
| street
  /-- Pot at the start of the street, and who raised last on the street before. -/
  | initiative
  /-- Pot at the start of the street, and each earlier street's raise count and last raiser. -/
  | summary
  /-- Every earlier edge, exactly. -/
  | full
  deriving DecidableEq, Repr, Inhabited

/-- The hindsight a lookback keeps: the engine's `Retrospect::active`. -/
abbrev
  Lookback.Kept
  :
    Lookback → Type
  | .street => Myopic
  | .initiative => Initiative
  | .summary => Gist
  | .full => Verbatim

instance
  (l : Lookback)
  :
    Hindsight l.Kept
  :=
    by
    cases l <;> dsimp [Lookback.Kept] <;> infer_instance

end Nlhe
