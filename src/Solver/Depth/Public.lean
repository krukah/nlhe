import Style

namespace Solver.Depth

/-- What everyone sees: the game, or that it is a seat's turn to pick. Nobody sees the picks. -/
inductive
  Public
    (Inner : Type)
    (seats : Nat)
  where
  | game (seen : Inner)
  | pick (seen : Inner) (who : Fin seats)
  deriving DecidableEq, Hashable

def
  Public.inner
    {Inner : Type}
    {seats : Nat}
  :
    Public Inner seats → Inner
  | .game seen => seen
  | .pick seen _ => seen

end Solver.Depth
