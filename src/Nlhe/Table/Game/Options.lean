import Nlhe.Table.Game.Everyone
import Nlhe.Cards.Board.Cards
import Nlhe.Cards.Deck.Deal
import Nlhe.Cards.Deck.Lowest

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- A seat decides here. -/
def
  isChoice
    (g : Game n)
  :
    Bool
  :=
    !g.mustStop && !g.mustDeal

theorem
  isChoice_iff
    {g : Game n}
  :
    g.isChoice = true ↔
      g.mustStop = false ∧
      g.mustDeal = false
  :=
    by
    simp [isChoice]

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

theorem
  mayFold_iff
    {g : Game n}
  :
    g.mayFold = true ↔
      g.isChoice = true ∧
      0 < g.toCall
  :=
    by
    simp [mayFold]

def
  mayCall
    (g : Game n)
  :
    Bool
  :=
    g.mayFold && g.toCall < g.toShove

theorem
  mayCall_iff
    {g : Game n}
  :
    g.mayCall = true ↔
      g.mayFold = true ∧
      g.toCall < g.toShove
  :=
    by
    simp [mayCall]

def
  mayCheck
    (g : Game n)
  :
    Bool
  :=
    g.isChoice && g.maxStake == g.actor.stake

theorem
  mayCheck_iff
    {g : Game n}
  :
    g.mayCheck = true ↔
      g.isChoice = true ∧
      g.maxStake = g.actor.stake
  :=
    by
    simp [mayCheck]

def
  mayRaise
    (g : Game n)
  :
    Bool
  :=
    g.isChoice && g.toRaise < g.toShove

theorem
  mayRaise_iff
    {g : Game n}
  :
    g.mayRaise = true ↔
      g.isChoice = true ∧
      g.toRaise < g.toShove
  :=
    by
    simp [mayRaise]

def
  mayShove
    (g : Game n)
  :
    Bool
  :=
    g.isChoice && g.toShove > 0

theorem
  mayShove_iff
    {g : Game n}
  :
    g.mayShove = true ↔
      g.isChoice = true ∧
      0 < g.toShove
  :=
    by
    simp [mayShove]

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

end Game
end Nlhe
