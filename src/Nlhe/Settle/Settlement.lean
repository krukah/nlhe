import Nlhe.Units
import Nlhe.Table.State
import Nlhe.Evaluation.Strength

namespace Nlhe

/-- Chips a seat risked and got back, without its cards. -/
structure
  PnL
  where
    reward : Chips
    risked : Chips
    status : State
  deriving DecidableEq, Repr, Inhabited

/-- Net result. The one place chips go negative, so the one place they are an `Int`. -/
def
  PnL.won
    (p : PnL)
  :
    Int
  :=
    (p.reward : Int) - (p.risked : Int)

/-- A seat's final result with the strength that earned it. -/
structure
  Settlement
  where
    pnl      : PnL
    strength : Strength
  deriving DecidableEq, Repr, Inhabited

namespace Settlement

def
  ante
    (risked   : Chips)
    (status   : State)
    (strength : Strength)
  :
    Settlement
  :=
    ⟨⟨0, risked, status⟩, strength⟩

def
  won
    (s : Settlement)
  :
    Int
  :=
    s.pnl.won

def
  add
    (s     : Settlement)
    (chips : Chips)
  :
    Settlement
  :=
    { s with pnl := { s.pnl with reward := s.pnl.reward + chips } }

def
  live
    (s : Settlement)
  :
    Bool
  :=
    s.pnl.status != .folding

end Settlement
end Nlhe
