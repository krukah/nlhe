import Nlhe.Table.Game.Everyone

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
