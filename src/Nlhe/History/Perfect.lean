import Nlhe.History.Witness
import Nlhe.History.Witness.Replay
import Nlhe.Cards.Observation.Futures
import Nlhe.History.Arrangement.OfList

namespace Nlhe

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
