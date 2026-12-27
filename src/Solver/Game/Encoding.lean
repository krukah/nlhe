import Solver.Game.Game
import Solver.Game.Menu

namespace Solver

/-- What a solve tells states apart by: what everyone sees, and what one seat sees. The menu is a function of
the public half, so states that look alike offer the same edges. -/
structure
  Encoding
    (G : Game)
  where
    Public   : Type
    Secret   : Type
    [publicEq : DecidableEq Public]
    [publicHash : Hashable Public]
    [secretEq : DecidableEq Secret]
    [secretHash : Hashable Secret]
    menu     : Public → Menu G.Edge
    publicOf : G.State → Public
    secretOf : G.State → G.Seat → Secret
    /-- The regret an edge starts with. -/
    prior    : G.Edge → Float := fun _ ↦ 0

namespace Encoding

variable
  {G    : Game}
  (code : Encoding G)

attribute [instance] publicEq publicHash secretEq secretHash

/-- An information set: all that a seat knows when it acts. -/
abbrev
  Info
  :
    Type
  :=
    code.Public × code.Secret

abbrev
  count
    (info : code.Info)
  :
    Nat
  :=
    (code.menu info.1).count

abbrev
  edge
    (info : code.Info)
    (i    : Fin (code.count info))
  :
    G.Edge
  :=
    (code.menu info.1).edge i

def
  infoOf
    (state : G.State)
    (seat  : G.Seat)
  :
    code.Info
  :=
    (code.publicOf state, code.secretOf state seat)

end Encoding
end Solver
