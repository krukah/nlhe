import Nlhe.Units
import Nlhe.Cards.Hole
import Nlhe.Table.State

namespace Nlhe

/-- A player at the table. `stake` is chips committed this street, `spent` chips committed
this hand, `stack` chips behind. -/
structure
  Seat
  where
    state : State
    stack : Chips
    stake : Chips
    spent : Chips
    cards : Hole
  deriving DecidableEq, Repr, Inhabited

namespace Seat

def
  sit
    (cards : Hole)
    (stack : Chips)
  :
    Seat
  :=
    ⟨.betting, stack, 0, 0, cards⟩

def
  win
    (s     : Seat)
    (chips : Chips)
  :
    Seat
  :=
    { s with stack := s.stack + chips }

/-- Commits chips from the stack. -/
def
  bet
    (s     : Seat)
    (chips : Chips)
  :
    Seat
  :=
    { s with stack := s.stack - chips, stake := s.stake + chips, spent := s.spent + chips }

def
  withState
    (s     : Seat)
    (state : State)
  :
    Seat
  :=
    { s with state }

def
  withCards
    (s     : Seat)
    (cards : Hole)
  :
    Seat
  :=
    { s with cards }

def
  resetStake
    (s : Seat)
  :
    Seat
  :=
    { s with stake := 0 }

/-- A bet the stack covers moves chips from behind to committed and creates none. -/
theorem
  bet_conserves
    (s      : Seat)
    (chips  : Chips)
    (afford : chips ≤ s.stack)
  :
    (s.bet chips).stack + (s.bet chips).spent = s.stack + s.spent
  :=
    by
    change s.stack - chips + (s.spent + chips) = s.stack + s.spent
    chips

end Seat
end Nlhe
