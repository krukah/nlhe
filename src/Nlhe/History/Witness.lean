import Nlhe.History.Arrangement
import Nlhe.Cards.Street.Index
import Nlhe.History.Arrangement.Deck
import Nlhe.History.Arrangement.Street
import Nlhe.History.Arrangement.Justify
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
  :=buyIn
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

end Witness

end Nlhe
