import Nlhe.Table.Game

namespace Nlhe

namespace Game

variable
  {n : Nat}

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

theorem
  mustDeal_iff
    {g : Game n}
  :
    g.mustDeal = true ↔
      g.street ≠ .rive ∧
      g.isEveryoneAlright = true
  :=
    by
    simp [mustDeal]

/-- A blind is still owed. -/
def
  mustPost
    (g : Game n)
  :
    Bool
  :=
    g.street == .pref && g.pot < smallBlind + bigBlind

theorem
  mustPost_iff
    {g : Game n}
  :
    g.mustPost = true ↔
      g.street = .pref ∧
      g.pot < smallBlind + bigBlind
  :=
    by
    simp [mustPost]

end Game
end Nlhe
