import Nlhe.Cards.Isomorphism
import Nlhe.Cards.Observation.Canonical
import Nlhe.Cards.Observation.Position
import Nlhe.Cards.Board
import Nlhe.Cards.Board.Sigma
import Nlhe.Cards.Board.Seq
import Nlhe.Cards.Board.Permute
import Nlhe.Cards.Board.Fill
import Nlhe.Cards.Deck
import Nlhe.Cards.Deck.Deal
import Nlhe.Table.Game
import Nlhe.Table.Game.Legal

namespace Nlhe

/-- The engine's `Arrangement`, laid out as its `ObservationSeq`: what the seat sees, an
`Observation`, and the order the board was dealt in, a `Lehmer` code. The engine keeps up to seven
cards in a row, but the order within the hole is only presentation: a hole has no `Lehmer`, so it
has no order, and the board has one, so it keeps its deal order. -/
structure
  Arrangement
  where
    ofSeq ::
    private seen : Observation
    private perm : Lehmer.Order seen.board.size
  deriving DecidableEq

namespace Arrangement

theorem
  overlaps_false
    {a : Hand}
    {b : Hand}
  :
    a.overlaps b = false ↔ Disjoint a.toFinset b.toFinset
  :=
    by
    rw [← Bool.not_eq_true, Hand.overlaps_iff, not_not]

/-- What the cards show their holder, order forgotten: the engine's `observation`. -/
def
  observation
    (a : Arrangement)
  :
    Observation
  :=
    a.seen

/-- The deal order of the board. -/
def
  order
    (a : Arrangement)
  :
    Lehmer.Order a.observation.board.size
  :=
    a.perm

/-- An arrangement is an observation and an order of its board. -/
def
  equivSigma
  :
    Arrangement ≃ Σ o : Observation, Lehmer.Order o.board.size
  where
    toFun a := ⟨a.observation, a.order⟩
    invFun x := ⟨x.1, x.2⟩
    left_inv _ := rfl
    right_inv _ := rfl

/-- The hole: the engine's `pocket`. -/
def
  pocket
    (a : Arrangement)
  :
    Hole
  :=
    a.seen.pocket

/-- The board as dealt: the engine's `public` (a Lean keyword). -/
def
  board
    (a : Arrangement)
  :
    Board
  :=
    Board.equivSigma.symm ⟨⟨a.seen.board, a.seen.sized⟩, a.perm⟩

@[simp]
theorem
  pocket_observation
    (a : Arrangement)
  :
    a.observation.pocket = a.pocket
  :=
    rfl

@[simp]
theorem
  board_observation
    (a : Arrangement)
  :
    a.observation.board = a.board.toHand
  :=
    rfl

theorem
  apart
    (a : Arrangement)
  :
    a.pocket.toHand.overlaps a.board.toHand = false
  :=
    a.seen.overlaps_pocket_board

theorem
  disjoint
    (a : Arrangement)
  :
    Disjoint a.pocket.toHand.toFinset a.board.toHand.toFinset
  :=
    overlaps_false.mp a.apart

end Arrangement

end Nlhe
