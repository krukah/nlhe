import Nlhe.Units
import Nlhe.Table.State
import Nlhe.Evaluation.Strength.Order
import Nlhe.Settle.PnL

namespace Nlhe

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
