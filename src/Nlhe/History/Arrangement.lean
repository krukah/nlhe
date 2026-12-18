import Nlhe.Cards.Isomorphism
import Nlhe.Cards.Observation.Canonical
import Nlhe.Cards.Observation.Position
import Nlhe.Cards.Board
import Nlhe.Cards.Board.Permute
import Nlhe.Cards.Board.Fill
import Nlhe.Cards.Deck
import Nlhe.Table.Game
import Nlhe.Table.Game.Options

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

/-- Arrangements are a hole and a board, none shared. -/
def
  equivParts
  :
    Arrangement ≃ {x : Hole × Board // x.1.toHand.overlaps x.2.toHand = false}
  where
    toFun a := ⟨(a.pocket, a.board), a.apart⟩
    invFun x := ⟨Observation.equivParts.symm ⟨(x.1.1, x.1.2.toHand), x.1.2.sized_toHand, x.2⟩, x.1.2.order⟩
    left_inv _ := rfl
    right_inv _ := rfl

/-- A hole and a board, none shared. -/
def
  ofParts
    (pocket : Hole)
    (board  : Board)
    (apart  : pocket.toHand.overlaps board.toHand = false)
  :
    Arrangement
  :=
    equivParts.symm ⟨(pocket, board), apart⟩

@[ext]
theorem
  ext
    {a      : Arrangement}
    {b      : Arrangement}
    (pocket : a.pocket = b.pocket)
    (board  : a.board = b.board)
  :
    a = b
  :=
    equivParts.injective (Subtype.ext (Prod.ext pocket board))

instance
  :
    DecidableEq Arrangement
  :=
    fun a b =>
      if same : a.pocket = b.pocket ∧ a.board = b.board then isTrue (ext same.1 same.2)
      else isFalse fun eq => same (eq ▸ ⟨rfl, rfl⟩)

/-- A hole and a board, if they share no card. -/
def
  ofParts?
    (pocket : Hole)
    (board  : Board)
  :
    Option Arrangement
  :=
    if apart : pocket.toHand.overlaps board.toHand = false then some (ofParts pocket board apart) else none

/-- Two hole cards, then the board as dealt: the engine's `From<Vec<Card>>`, checked. -/
def
  ofList?
  :
    List Card → Option Arrangement
  | a :: b :: rest => do ofParts? (← Hole.ofCards? a b) (← Board.ofList? rest)
  | _ => none

/-- The cards, hole low to high, then the board as dealt: the engine's `vec`. -/
def
  vec
    (a : Arrangement)
  :
    List Card
  :=
    a.pocket.toHand.cards ++ a.board.toList

def
  len
    (a : Arrangement)
  :
    Nat
  :=
    a.vec.length

def
  get?
    (a : Arrangement)
    (i : Nat)
  :
    Option Card
  :=
    a.vec[i]?

def
  contains
    (a : Arrangement)
    (c : Card)
  :
    Bool
  :=
    a.pocket.toHand.contains c || a.board.toHand.contains c

/-- The street the board reaches. -/
def
  street
    (a : Arrangement)
  :
    Street
  :=
    a.board.street

/-- The cards revealed on `s`: the hole on preflop, the flop's three, a turn, a river. -/
def
  revealed
    (a : Arrangement)
    (s : Street)
  :
    List Card
  :=
    (a.vec.drop (s.nObserved - s.nRevealed)).take s.nRevealed

/-- Hole, flop, turn and river as sets; a street not dealt is empty. -/
def
  streets
    (a : Arrangement)
  :
    Vector Hand 4
  :=
    #v[.pref, .flop, .turn, .rive].map (Hand.ofList ∘ a.revealed)

/-- Every card seen: the engine's `Hand::from(arrangement)`. -/
def
  toHand
    (a : Arrangement)
  :
    Hand
  :=
    a.pocket.toHand.union a.board.toHand

/-- The cards not dealt. -/
def
  deck
    (a : Arrangement)
  :
    Deck
  :=
    .ofHand a.toHand.complement

/-- The draws that dealt the board, street by street. -/
def
  draws
    (a : Arrangement)
  :
    List Action
  :=
    ([Street.flop, .turn, .rive].filter (·.toNat ≤ a.street.toNat)).map fun s => .draw (Hand.ofList (a.revealed s))

instance
  :
    ToString Arrangement
  :=
    ⟨fun a => " ".intercalate (a.vec.map toString)⟩

instance
  :
    Repr Arrangement
  :=
    ⟨fun a _ => toString a⟩

end Arrangement

end Nlhe
