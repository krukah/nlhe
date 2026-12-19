import Nlhe.Table.Act

namespace Nlhe

namespace Game

variable
  {n : Nat}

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
    start 0 #v[buyIn, buyIn] holes

/-- The heads-up root under a placeholder deal. Betting never reads the cards. -/
def
  root
  :
    Game 2
  :=
    rootWith #v[Hole.placeholder 0, Hole.placeholder 1]

end Game
end Nlhe
