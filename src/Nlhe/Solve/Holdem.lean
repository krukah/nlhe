import Nlhe.Cards.Hand.Cards
import Nlhe.Cards.HandIterator
import Nlhe.Cards.Isomorphism
import Nlhe.Cards.Observation.OfHole
import Nlhe.Cfr.Gridded
import Nlhe.Info.Abstraction
import Nlhe.Info.Abstraction.UInt16
import Nlhe.Info.Hindsight.Myopic
import Nlhe.Settle.PnL
import Nlhe.Table.Payout
import Solver.Exact
import Solver.Nest
import Solver.Trainer

/-!
No-Limit Hold'em as the solver sees it. A state is a `Node`: the hand, and the edges that reached it.
-/
namespace Nlhe

instance
  :
    Hashable Hand
  :=
    ⟨fun hand ↦ hash hand.toBits⟩

deriving instance Hashable for Edge
deriving instance Hashable for Action

/-- `k` cards of `cards`, in the order that `code` names. Every order is as likely as any other when `code` is
drawn below `cards.length.descFactorial k`, so every set of cards is too. -/
def
  choose
  :
    Nat → List Card → Nat → List Card
  | 0, _, _ => []
  | k + 1, cards, code =>
    match cards[code % cards.length]? with
    | some card => card :: choose k (cards.eraseIdx (code % cards.length)) (code / cards.length)
    | none => []

/-- How many ways there are to `choose`. -/
def
  choices
  :
    Nat → Nat → Nat
  | 0, _ => 1
  | k + 1, cards => cards * choices k (cards - 1)

namespace Node

variable
  {r : Regime}
  {n : Nat}

/-- The state after a deal of the next street's cards. -/
def
  reveal
    (x     : Node r n)
    (cards : List Card)
  :
    Node r n
  :=
    ⟨x.game.act (.draw (.ofList cards)), .draw :: x.past⟩

/-- How many cards come next. -/
def
  due
    (x : Node r n)
  :
    Nat
  :=
    (x.game.street.next?.map Street.nRevealed).getD 0

/-- How often this street has been raised, as the grid counts it. -/
def
  depth
    (x : Node r n)
  :
    Nat
  :=
    (Hindsight.subgame (Hindsight.recall n x.game.banked x.past : Myopic)).aggression

/-- What the hand pays each seat, in chips. -/
def
  pays
    (x : Node r n)
  :
    Solver.Row n
  :=
    x.game.settlements.map fun settlement ↦ .ofInt settlement.won

end Node

/-- Hold'em on the bet grid of `r`, between `rivals + 1` seats. -/
@[reducible]
def
  holdem
    (r      : Regime)
    (rivals : Nat)
  :
    Solver.Game
  :=
    {
      rivals
      State := Node r (rivals + 1)
      Edge
      node := fun x ↦
        match x.game.turn with
        | .terminal => .over fun _ ↦ x.pays
        | .choice who => .seat who
        | .chance =>
          let deck := x.game.deck.toHand.cards
          .chance (choices x.due deck.length - 1) fun i ↦ x.reveal (choose x.due deck i)
      apply := Node.follow
      same := fun x a b ↦ (x.game.actionize a).map x.game.snap = (x.game.actionize b).map x.game.snap
    }

instance
  {n : Nat}
  {H : Type}
  [Hindsight H]
  :
    Hashable (Public n H)
  :=
    ⟨fun seen ↦ hash seen.key⟩

instance
  :
    Hashable Abstraction
  :=
    ⟨fun bucket ↦ hash bucket.toUInt16⟩

instance
  :
    Hashable Isomorphism
  :=
    ⟨fun iso ↦ hash (iso.toObservation.pocket.toHand.toBits, iso.toObservation.board.toBits)⟩

instance
  :
    Hashable Hole
  :=
    ⟨fun hole ↦ hash hole.toHand.toBits⟩

/-- The bucket each hand is known by. -/
abbrev
  Buckets
  :=
    Observation → Abstraction

/-- The bucket of a hole on a board. Cards that overlap are no hand, and are lumped together. -/
def
  Buckets.of
    (buckets : Buckets)
    (hole    : Hole)
    (board   : Hand)
  :
    Abstraction
  :=
    match Observation.ofHole? hole board with
    | some seen => buckets seen
    | none => .mk .pref ⟨0, by decide⟩

/-- The regret training starts an edge from, in chips. It is far above what one visit moves, so that it lasts for
hundreds of them. -/
def
  Edge.bias
    (e : Edge)
  :
    Float
  :=
    if e.isFolded then 100 else if e.isShove then 0 else if e.isRaise then 10 else 50

/-- Everyone sees the betting, as far back as `H` remembers it, and each seat its own bucket. -/
@[reducible]
def
  gridded
    (r       : Regime)
    (rivals  : Nat)
    (H       : Type)
    [Hindsight H]
    [DecidableEq H]
    (buckets : Buckets)
  :
    Solver.Encoding (holdem r rivals)
  :=
    {
      Public := Public (rivals + 1) H
      Secret := Abstraction
      menu := fun seen ↦ .ofArray seen.menu.toArray .fold
      publicOf := fun x ↦ .observe r x.game x.past
      secretOf := fun x seat ↦ buckets.of (x.game.seat seat).cards x.game.board.toHand
      prior := Edge.bias
    }

/-- The hole cards. -/
@[reducible]
def
  holes
    (r      : Regime)
    (rivals : Nat)
  :
    Solver.Holding (holdem r rivals)
  :=
    {
      Hand := Hole
      hands := fun x ↦ ((HandIterator.of 2 x.game.board.toHand).toList.filterMap Hole.ofHand?).toArray
      held := fun x seat ↦ (x.game.seat seat).cards
      put := fun x seat hole ↦ { x with game := x.game.deal seat hole }
      clash := fun a b ↦ a.toHand.overlaps b.toHand
    }

/-- Hands told apart up to a change of suits. -/
@[reducible]
def
  bySuits
    {r       : Regime}
    {rivals  : Nat}
    (detours : Solver.Detours (holdem r rivals))
  :
    Solver.Grain ((holes r rivals).nest detours)
  :=
    {
      Key := Option Isomorphism
      key := fun x hole ↦ (Observation.ofHole? hole x.twin.real.game.board.toHand).map .of
    }

end Nlhe
