import Style
namespace Nlhe

/-- A player's betting status within a hand. `shoving` is all-in: no more decisions, still
contesting the pot. -/
inductive
  State
  where
  | betting
  | shoving
  | folding
  deriving DecidableEq, Repr, Inhabited

/-- Still competing for the pot. -/
def
  State.isActive
  :
    State → Bool
  | .folding => false
  | _ => true

end Nlhe
