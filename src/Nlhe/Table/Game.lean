import Nlhe.Cards.Board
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

/-- Exactly one seat has not folded. -/
def
  isEveryoneFolding
    (g : Game n)
  :
    Bool
  :=
    g.live.length == 1

/-- Every seat still in is all-in. -/
def
  isEveryoneShoving
    (g : Game n)
  :
    Bool
  :=
    g.live.all fun s => s.state == .shoving

/-- Every betting seat is in for the top stake. -/
def
  isEveryoneMatched
    (g : Game n)
  :
    Bool
  :=
    (g.seats.toList.filter fun s => s.state == .betting).all fun s => s.stake == g.maxStake

/-- Every seat has acted this street; preflop the blinds must come back around. -/
def
  isEveryoneTouched
    (g : Game n)
  :
    Bool
  :=
    g.ticker > n + if g.street = .pref then (if n = 2 then 1 else 2) else 0

def
  isEveryoneCalling
    (g : Game n)
  :
    Bool
  :=
    g.isEveryoneTouched && g.isEveryoneMatched

/-- The betting round is closed. -/
def
  isEveryoneAlright
    (g : Game n)
  :
    Bool
  :=
    g.isEveryoneCalling || g.isEveryoneFolding || g.isEveryoneShoving

/-- The hand is over: showdown, or one seat left. -/
def
  mustStop
    (g : Game n)
  :
    Bool
  :=
    if g.street = .rive then g.isEveryoneAlright else g.isEveryoneFolding

/-- The next street's cards are due. -/
def
  mustDeal
    (g : Game n)
  :
    Bool
  :=
    g.street != .rive && g.isEveryoneAlright

/-- A blind is still owed. -/
def
  mustPost
    (g : Game n)
  :
    Bool
  :=
    g.street == .pref && g.pot < smallBlind + bigBlind

/-- A seat decides here. -/
def
  isChoice
    (g : Game n)
  :
    Bool
  :=
    !g.mustStop && !g.mustDeal

def
  turn
    (g : Game n)
  :
    Turn n
  :=
    if g.mustStop then .terminal else if g.mustDeal then .chance else .choice g.actorIdx

def
  mayFold
    (g : Game n)
  :
    Bool
  :=
    g.isChoice && g.toCall > 0

def
  mayCall
    (g : Game n)
  :
    Bool
  :=
    g.mayFold && g.toCall < g.toShove

def
  mayCheck
    (g : Game n)
  :
    Bool
  :=
    g.isChoice && g.maxStake == g.actor.stake

def
  mayRaise
    (g : Game n)
  :
    Bool
  :=
    g.isChoice && g.toRaise < g.toShove

def
  mayShove
    (g : Game n)
  :
    Bool
  :=
    g.isChoice && g.toShove > 0

/-- Check where allowed, else fold. -/
def
  passive
    (g : Game n)
  :
    Action
  :=
    if g.mayCheck then .check else .fold

/-- Every card not in a hole or on the board. -/
def
  deck
    (g : Game n)
  :
    Deck
  :=
    .ofHand (g.seats.toList.foldl (fun h s => h.union s.cards.toHand) g.board.toHand).complement

/-- The lowest cards left for the next street: a deal for walks that never read the cards. -/
def
  runout
    (g : Game n)
  :
    Hand
  :=
    match g.street.next? with
    | none => .empty
    | some s => Hand.ofList (g.deck.lowest s.nRevealed)

/-- Samples the next street's cards. -/
def
  reveal
    (g   : Game n)
    (gen : StdGen)
  :
    Hand × StdGen
  :=
    match g.street.next? with
    | none => (.empty, gen)
    | some s =>
      let (cards, _, gen) := g.deck.deal gen s.nRevealed
      (Hand.ofList cards, gen)

/-- The canonical moves: nothing at a terminal, one deal at a chance node, one post while a
blind is owed, else raise, shove, call, fold, check as each is allowed. A raise or a deal has
more legal instances than the one listed; `isAllowed` admits them all. -/
def
  options
    (g : Game n)
  :
    List Action
  :=
    if g.mustStop then []
    else if g.mustDeal then [.draw g.runout]
    else if g.mustPost then [.blind g.toPost]
    else
      (if g.mayRaise then [.raise g.toRaise] else []) ++ (if g.mayShove then [.shove g.toShove] else [])
        ++ (if g.mayCall then [.call g.toCall] else [])
        ++ (if g.mayFold then [.fold] else [])
        ++ (if g.mayCheck then [.check] else [])

/-- Whether an action is legal here. A raise is bounded by the minimum raise and the stack, a
deal by the deck and the street; every other action must be the canonical one. -/
def
  isAllowed
    (g : Game n)
  :
    Action → Bool
  | .raise chips => g.mayRaise && decide (g.toRaise ≤ chips) && decide (chips < g.toShove)
  | .draw cards =>
    g.mustDeal && !g.mustStop && cards.subset g.deck.toHand
      && (g.street.next?.any fun s => cards.size == s.nRevealed)
  | .blind chips => g.isChoice && g.mustPost && chips == g.toPost
  | .shove chips => g.isChoice && !g.mustPost && g.mayShove && chips == g.toShove
  | .call chips => g.isChoice && !g.mustPost && g.mayCall && chips == g.toCall
  | .fold => g.isChoice && !g.mustPost && g.mayFold
  | .check => g.isChoice && !g.mustPost && g.mayCheck

/-- Legality as a proposition, so a move can carry its own proof. -/
def
  Legal
    (g : Game n)
    (a : Action)
  :
    Prop
  :=
    g.isAllowed a = true

instance
  (g : Game n)
  (a : Action)
  :
    Decidable (g.Legal a)
  :=
    by
      unfold Legal
      infer_instance

end Game
end Nlhe
