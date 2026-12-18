import Nlhe.Cards.Board
import Nlhe.Cards.Board.Street
import Nlhe.Cards.Board.Empty
import Nlhe.Cards.Deck
import Nlhe.Betting.Action
import Nlhe.Table.Seat
import Nlhe.Table.Turn

namespace Nlhe

/-- The most seats a table has: ten. -/
abbrev
  maxSeats
  :
    Nat
  :=
    10

/-- The memoryless state of a No-Limit Hold'em hand between `n` players: the present, and
nothing of the path that reached it. The dealer is a seat that exists, so the table is never
empty. -/
structure
  Game
    (n : Nat)
  where
    pot    : Chips
    board  : Board
    seats  : Vector Seat n
    dealer : Fin n
    /-- Seats past the button the action has travelled this street. -/
    ticker : Nat

namespace Game

variable
  {n : Nat}

/-- Running `(largest, second largest)`. -/
def
  podium
    (top   : Chips × Chips)
    (value : Chips)
  :
    Chips × Chips
  :=
    if value > top.1 then (value, top.1) else if value > top.2 then (top.1, value) else top

def
  street
    (g : Game n)
  :
    Street
  :=
    g.board.street

def
  seat
    (g : Game n)
    (i : Fin n)
  :
    Seat
  :=
    g.seats[i.val]'i.isLt

/-- The seat to act. -/
def
  actorIdx
    (g : Game n)
  :
    Fin n
  :=
    ⟨(g.dealer.val + g.ticker) % n, Nat.mod_lt _ g.dealer.pos⟩

def
  actor
    (g : Game n)
  :
    Seat
  :=
    g.seat g.actorIdx

/-- Seats that have not folded. -/
def
  live
    (g : Game n)
  :
    List Seat
  :=
    g.seats.toList.filter fun s => s.state != .folding

/-- Chips behind, summed over the table. -/
def
  behind
    (g : Game n)
  :
    Chips
  :=
    (g.seats.toList.map Seat.stack).sum

/-- Every chip in play. -/
def
  total
    (g : Game n)
  :
    Chips
  :=
    g.pot + g.behind

/-- Chips in the pot before this street's bets. -/
def
  banked
    (g : Game n)
  :
    Chips
  :=
    g.pot - (g.seats.toList.map Seat.stake).sum

def
  maxStake
    (g : Game n)
  :
    Chips
  :=
    (g.seats.toList.map Seat.stake).foldl max 0

/-- Second-largest live stack: the most that can still be put at risk. -/
def
  effective
    (g : Game n)
  :
    Chips
  :=
    ((g.live.map Seat.stack).foldl podium (0, 0)).2

def
  toCall
    (g : Game n)
  :
    Chips
  :=
    g.maxStake - g.actor.stake

theorem
  toCall_pos_iff
    {g : Game n}
  :
    0 < g.toCall ↔ g.actor.stake < g.maxStake
  :=
    Nat.sub_pos_iff_lt

def
  toShove
    (g : Game n)
  :
    Chips
  :=
    g.actor.stack

def
  toPost
    (g : Game n)
  :
    Chips
  :=
    if g.pot < smallBlind then min smallBlind g.actor.stack else min bigBlind g.actor.stack

/-- Minimum raise: the call, plus the larger of the last raise's increment and a big blind. -/
def
  toRaise
    (g : Game n)
  :
    Chips
  :=
    let top := (g.live.map Seat.stake).foldl podium (0, 0)
    top.1 - g.actor.stake + max (top.1 - top.2) bigBlind

end Game
end Nlhe
