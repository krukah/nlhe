import Solver.Game.Menu
import Solver.Leduc.Edge

namespace Solver.Leduc

/-- How a round of betting stands, while it lasts. -/
inductive
  Spot
  where
  | start
  | check
  | bet
  | checkBet
  | betRaise
  | checkBetRaise
  deriving DecidableEq, Hashable

namespace Spot

def
  bets
  :
    Spot → Nat
  | .start => 0
  | .check => 0
  | .bet => 1
  | .checkBet => 1
  | .betRaise => 2
  | .checkBetRaise => 2

def
  actor
  :
    Spot → Fin 2
  | .start => 0
  | .check => 1
  | .bet => 1
  | .checkBet => 0
  | .betRaise => 0
  | .checkBetRaise => 1

/-- One more bet, while the round allows it. -/
def
  raise?
  :
    Spot → Option Spot
  | .start => some .bet
  | .check => some .checkBet
  | .bet => some .betRaise
  | .checkBet => some .checkBetRaise
  | .betRaise => none
  | .checkBetRaise => none

def
  menu
    (spot : Spot)
  :
    Menu Edge
  :=
    match spot.bets with
    | 0 => ⟨#[.check, .raise], by decide⟩
    | 1 => ⟨#[.fold, .call, .raise], by decide⟩
    | _ => ⟨#[.fold, .call], by decide⟩

/-- What each seat has put in when the actor folds here, in a round whose bets are `size`. -/
def
  folded
    (spot : Spot)
    (base : Nat)
    (size : Nat)
  :
    Fin 2 → Nat
  :=
    fun seat ↦ base + size * spot.bets - (if seat = spot.actor then size else 0)

end Spot
end Solver.Leduc
