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

end Nlhe
