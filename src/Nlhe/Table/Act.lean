import Nlhe.Table.Game
import Nlhe.Table.Game.Options
import Nlhe.Table.Game.Everyone
import Nlhe.Cards.Board.Advance

namespace Nlhe
namespace Game

variable
  {n : Nat}

/-- Rewrites the seat to act. -/
def
  setActor
    (g : Game n)
    (f : Seat → Seat)
  :
    Game n
  :=
    { g with seats := g.seats.set g.actorIdx.val (f g.actor) g.actorIdx.isLt }

/-- Walks the ticker to the next betting seat, giving up after one lap. -/
def
  seek
  :
    Nat → Game n → Game n
  | 0, g => g
  | fuel + 1, g =>
    let g := { g with ticker := g.ticker + 1 }
    if g.actor.state = .betting then g else seek fuel g

/-- Seeking moves only the ticker. -/
theorem
  seek_eq_ticker
    (fuel : Nat)
    (g    : Game n)
  :
    seek fuel g = { g with ticker := (seek fuel g).ticker }
  :=
    by
    induction fuel generalizing g with
    | zero => rfl
    | succ fuel ih =>
      simp only [seek]
      split
      · rfl
      · rw [ih]

/-- Moves the action on, unless the round has closed. An open round has a betting seat, so one
lap finds it. -/
def
  nextPlayer
    (g : Game n)
  :
    Game n
  :=
    if g.isEveryoneAlright then g else seek n g

def
  addPot
    (g     : Game n)
    (chips : Chips)
  :
    Game n
  :=
    { g with pot := g.pot + chips }

/-- Marks the actor all-in once the stack is empty. -/
def
  allIn
    (g : Game n)
  :
    Game n
  :=
    if g.actor.stack = 0 then g.setActor (·.withState .shoving) else g

/-- Moves chips from the actor into the pot; an emptied stack is all-in. -/
def
  bet
    (g     : Game n)
    (chips : Chips)
  :
    Game n
  :=
    ((g.setActor (·.bet chips)).addPot chips).allIn

def
  fold
    (g : Game n)
  :
    Game n
  :=
    g.setActor (·.withState .folding)

/-- Puts a new board up and returns the action to the button. -/
def
  reveal'
    (g     : Game n)
    (board : Board)
  :
    Game n
  :=
    { g with board, ticker := 0 }

/-- Clears the street's stakes. -/
def
  nextStreet
    (g : Game n)
  :
    Game n
  :=
    { g with seats := g.seats.map Seat.resetStake }

/-- The transition, unvalidated. A deal of the wrong size leaves the state alone. -/
def
  act
    (g : Game n)
  :
    Action → Game n
  | .check => g.nextPlayer
  | .fold => g.fold.nextPlayer
  | .call chips | .blind chips | .raise chips | .shove chips => (g.bet chips).nextPlayer
  | .draw cards =>
    match g.board.advance? cards with
    | none => g
    | some board => (g.reveal' board).nextPlayer.nextStreet

/-- The transition, for a move that carries its legality. -/
def
  apply
    (g : Game n)
    (a : Action)
    (_ : g.Legal a)
  :
    Game n
  :=
    g.act a

def
  apply?
    (g : Game n)
    (a : Action)
  :
    Option (Game n)
  :=
    if g.isAllowed a then some (g.act a) else none

/-- Hole cards dealt, no blinds posted. Heads-up the button posts first. -/
def
  preblind
    (dealer : Fin n)
    (behind : Vector Chips n)
    (holes  : Vector Hole n)
  :
    Game n
  where
    pot    := 0
    board  := .empty
    seats  := Vector.ofFn fun i => Seat.sit (holes[i.val]'i.isLt) (behind[i.val]'i.isLt)
    dealer := dealer
    ticker := if n = 2 then 0 else 1

def
  post
    (g : Game n)
  :
    Game n
  :=
    g.act (.blind g.toPost)

/-- A hand with both blinds posted. -/
def
  start
    (dealer : Fin n)
    (behind : Vector Chips n)
    (holes  : Vector Hole n)
  :
    Game n
  :=
    (preblind dealer behind holes).post.post

/-- Sets one seat's hole cards. -/
def
  deal
    (g    : Game n)
    (i    : Fin n)
    (hole : Hole)
  :
    Game n
  :=
    { g with seats := g.seats.set i.val ((g.seat i).withCards hole) i.isLt }

/-- The heads-up root with these hole cards: blinds posted, 100bb stacks, seat 0 on the button. -/
def
  rootWith
    (holes : Vector Hole 2)
  :
    Game 2
  :=
    start 0 #v[buyin, buyin] holes

/-- The heads-up root under a placeholder deal. Betting never reads the cards. -/
def
  root
  :
    Game 2
  :=
    rootWith #v[Hole.placeholder 0, Hole.placeholder 1]

end Game
end Nlhe
