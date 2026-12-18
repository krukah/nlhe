import Nlhe.Units
import Nlhe.Table.State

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

end Nlhe
