import Style
universe u v w

namespace Nlhe

/-- A game as a transition system. `Move s` is the type of moves legal at `s`, so an illegal
move is not a value and `step` is total with no failure case. A state with no moves is terminal. -/
class
  Rules
    (σ : Type u)
  where
    Move : σ → Type v
    step : (s : σ) → Move s → σ

/-- A game every line of which ends: no infinite play from any state. -/
class
  Terminating
    (σ : Type u)
    [Rules.{u, v} σ]
  :
    Prop
  where
    wf : WellFounded fun (t s : σ) => ∃ m : Rules.Move s, t = Rules.step s m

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
