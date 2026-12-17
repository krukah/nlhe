import Nlhe.History.Arrangement
import Nlhe.History.Recall

namespace Nlhe

/-- The engine's `Witness`: a hand from one seat's view, its own cards and the board as dealt,
the actions after the blinds, the chips behind (the engine's `stacks`) and the button, at a table
of at most `maxSeats`. -/
structure
  Witness
    (n : Nat)
  where
    pov     : Turn n
    behind  : Vector Chips n
    dealer  : Fin n
    actions : List Action
    reveals : Arrangement
    few     : n ≤ maxSeats := by decide
  deriving DecidableEq

namespace Witness

variable
  {n : Nat}
  (w : Witness n)

/-- The start of a hand, 100bb deep with seat 0 on the button: the engine's `initial_with`
under its defaults. -/
def
  initial
    [NeZero n]
    (pov     : Turn n)
    (reveals : Arrangement)
    (few     : n ≤ maxSeats := by decide)
  :
    Witness n
  :=
    ⟨pov, .replicate n buyin, 0, [], reveals, few⟩

def
  withPov
    (pov : Turn n)
  :
    Witness n
  :=
    { w with pov }

def
  turn
  :
    Turn n
  :=
    w.pov

def
  arr
  :
    Arrangement
  :=
    w.reveals

/-- The seat's observation. -/
def
  seen
  :
    Observation
  :=
    w.arr.observation

/-- Deals each listed seat but `pov` a hole off the deck, lowest cards first; the deck holds two
cards a seat, so it never runs out. -/
def
  dealOthers
    (pov : Turn n)
  :
    (seats : List (Fin n)) → (d : Deck) → 2 * seats.length ≤ d.size → Game n → Game n
  | [], _, _, g => g
  | i :: rest, d, room, g =>
    have two : 2 ≤ d.size := by
      simp at room
      omega
    if pov = .choice i then dealOthers pov rest d (by
      simp at room
      omega) g
    else
      dealOthers pov rest (d.lowestHole two).2 (by
        rw [Deck.size_lowestHole]
        simp at room
        omega)
        (g.deal i (d.lowestHole two).1)

/-- The hand before the blinds: the seat's own hole everywhere, then every other seat dealt
off the deck it cannot see, lowest cards first. Ten seats take at most twenty of the forty-five
cards left. -/
def
  base
  :
    Game n
  :=
    dealOthers w.pov (List.finRange n) w.arr.deck
      (by
        have := w.few
        have := w.arr.le_size_deck
        simp only [List.length_finRange, maxSeats] at *
        omega)
      (Game.preblind w.dealer w.behind (.replicate n w.arr.pocket))

instance
  :
    Recall (Witness n) n
  where
    root w := w.base.post.post
    actions w := w.actions

def
  head
  :
    Game n
  :=
    Recall.head w

def
  street
  :
    Street
  :=
    w.head.street

/-- The street the draws reached. -/
def
  drawn
  :
    Street
  :=
    .ofIndex (w.actions.countP Action.isChance)

/-- The cards say more than the head shows. -/
def
  canKnow
  :
    Bool
  :=
    w.head.street.toNat < w.arr.street.toNat

/-- A draw is due and the cards supply it. -/
def
  canDeal
  :
    Bool
  :=
    w.canKnow && w.head.turn == .chance

/-- Draws inserted while one is due. -/
def
  sprout
  :
    Nat → Witness n → Witness n
  | 0, w => w
  | fuel + 1, w =>
    match w.canDeal, w.head.street.next? with
    | true, some next => sprout fuel { w with actions := w.actions ++ [.draw (Hand.ofList (w.arr.revealed next))] }
    | _, _ => w

/-- Trailing draws removed. -/
def
  recoil
  :
    Nat → Witness n → Witness n
  | 0, w => w
  | fuel + 1, w => if w.canDeal then recoil fuel { w with actions := w.actions.dropLast } else w

def
  canPush
    (a : Action)
  :
    Bool
  :=
    w.head.isAllowed a

def
  canUndo
  :
    Bool
  :=
    !w.actions.isEmpty

/-- The seat to act is ours, and the cards say no more than the head shows. -/
def
  canPlay
  :
    Bool
  :=
    w.head.turn == w.pov && w.head.street == w.arr.street

/-- The cards cover every decision so far. -/
def
  canObserve
  :
    Bool
  :=
    w.head.street == w.arr.street || (w.head.turn == .chance && w.head.street.next? == some w.arr.street)

/-- An action, then any draws it makes due: the engine's `try_push`. -/
def
  push?
    (a : Action)
  :
    Option (Witness n)
  :=
    if w.canPush a then some (sprout 4 { w with actions := w.actions ++ [a] }) else none

/-- The last action and the draws after it taken back. -/
def
  undo
  :
    Witness n
  :=
    recoil 4 { w with actions := w.actions.dropLast }

def
  reset
  :
    Witness n
  :=
    { w with actions := [] }

/-- A seat's view of a line: the engine's `try_arrange`. -/
def
  tryArrange
    [NeZero n]
    (pov     : Turn n)
    (reveals : Arrangement)
    (actions : List Action)
    (few     : n ≤ maxSeats := by decide)
  :
    Option (Witness n)
  :=
    actions.foldlM (fun w a => w.push? a) (initial pov reveals few)

/-- The decisions on one street. -/
def
  decisions
    (s : Street)
  :
    List Action
  :=
    (w.actions.foldl (fun (acc : Street × List Action) a =>
      if a.isChance then ((acc.1.next?).getD .rive, acc.2)
      else if acc.1 = s then (acc.1, acc.2 ++ [a]) else acc) (.pref, [])).2

/-- Each decision: who made it, what, and on which street. -/
def
  plays
  :
    List (Fin n × Action × Street)
  :=
    (Recall.steps w).filterMap fun (g, a) =>
      if a.isChoice then g.turn.seat?.map fun seat => (seat, a, g.street) else none

/-- The last seat to bet or raise. -/
def
  aggressor
  :
    Option (Fin n)
  :=
    ((w.plays.filter fun (_, a, _) => a.isAggro).map (·.1)).getLast?

def
  revealed
    (s : Street)
  :
    List Card
  :=
    w.arr.revealed s

/-- The board dealt so far, in order. -/
def
  board
  :
    List Card
  :=
    ([Street.flop, .turn, .rive].filter (·.toNat ≤ w.head.street.toNat)).flatMap w.revealed

/-- The board the draws dealt is the one the cards say. -/
def
  aligned
  :
    Bool
  :=
    w.arr.board.toHand == (w.actions.foldl (fun h a => match a with | .draw d => h.union d | _ => h) .empty)

/-- The actions up to the end of street `s`. -/
def
  truncate
    (s : Street)
  :
    Witness n
  :=
    let kept := ((Recall.states w).tail.zip w.actions).takeWhile (·.1.street.toNat ≤ s.toNat)
    sprout 4 { w with actions := kept.map (·.2) }

/-- New cards, the draws rewritten to deal them. -/
def
  replace
    (reveals : Arrangement)
  :
    Witness n
  :=
    let swap := fun (acc : List Action × List Action) a =>
      if a.isChance then match acc.2 with
        | d :: rest => (acc.1 ++ [d], rest)
        | [] => (acc.1 ++ [a], [])
      else (acc.1 ++ [a], acc.2)
    { w with actions := (w.actions.foldl swap ([], reveals.draws)).1, reveals }

end Witness

/-- The engine's `Perfect`: a hand with every seat's cards, for training. -/
structure
  Perfect
    (n : Nat)
  where
    root    : Game n
    actions : List Action

instance
  {n : Nat}
  :
    Recall (Perfect n) n
  where
    root p := p.root
    actions p := p.actions

namespace Perfect

variable
  {n : Nat}

/-- A seat's view completed by one hole for everyone else. -/
def
  ofWitness
    (w    : Witness n)
    (hole : Hole)
  :
    Perfect n
  :=
    let fixed := (List.finRange n).foldl (fun g i => if w.pov = .choice i then g else g.deal i hole) w.base
    ⟨fixed.post.post, w.actions⟩

/-- One seat's view: its own hole and the board as the draws dealt it. -/
def
  erase
    [NeZero n]
    (p    : Perfect n)
    (hero : Fin n)
    (few  : n ≤ maxSeats := by decide)
  :
    Option (Witness n)
  :=
    do
    let reveals ← Arrangement.ofParts? (p.root.seat hero).cards (← Board.ofList? (Recall.dealt p))
    Witness.tryArrange (.choice hero) reveals (p.actions.filter Action.isChoice) few

end Perfect

/-- The uniform prior over the opponent's holdings: each hole it could hold beside the shared
board, and the hand completed with it. -/
def
  Witness.possibilities
    {n : Nat}
    (w : Witness n)
  :
    List (Observation × Perfect n)
  :=
    w.seen.opponents.map fun v => (v, Perfect.ofWitness w v.pocket)

end Nlhe
