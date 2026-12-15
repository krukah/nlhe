import Nlhe.Cards.Isomorphism
import Nlhe.Cards.Board
import Nlhe.Cards.Deck
import Nlhe.Table.Game

namespace Nlhe

/-- The engine's `Arrangement`: the hole, then the board in the order dealt. The engine keeps up to
seven cards in a row; the order within the hole is only presentation, so here the hole is a set,
a `Hole` word, and the board a `Board`, which keeps its deal order. None shared. -/
structure Arrangement where
  private ofParts ::
  private hole : Hole
  private board' : Board
  private apart : hole.toHand.overlaps board'.toHand = false

namespace Arrangement

private theorem overlaps_false {a b : Hand} : a.overlaps b = false ↔ Disjoint a.toFinset b.toFinset := by
  rw [← Bool.not_eq_true, Hand.overlaps_iff, not_not]

/-- The hole: the engine's `pocket`. -/
def pocket (a : Arrangement) : Hole := a.hole

/-- The board as dealt: the engine's `public` (a Lean keyword). -/
def board (a : Arrangement) : Board := a.board'

theorem disjoint (a : Arrangement) : Disjoint a.pocket.toHand.toFinset a.board.toHand.toFinset :=
  overlaps_false.mp a.apart

@[ext] theorem ext {a b : Arrangement} (pocket : a.pocket = b.pocket) (board : a.board = b.board) : a = b := by
  cases a; cases b; simp_all [Arrangement.pocket, Arrangement.board]

instance : DecidableEq Arrangement := fun a b =>
  if same : a.pocket = b.pocket ∧ a.board = b.board then isTrue (ext same.1 same.2)
  else isFalse fun eq => same (eq ▸ ⟨rfl, rfl⟩)

/-- A hole and a board, if they share no card. -/
def ofParts? (pocket : Hole) (board : Board) : Option Arrangement :=
  if apart : pocket.toHand.overlaps board.toHand = false then some ⟨pocket, board, apart⟩ else none

/-- Arrangements are a hole and a board, none shared. -/
def equivParts : Arrangement ≃ {x : Hole × Board // x.1.toHand.overlaps x.2.toHand = false} where
  toFun a := ⟨(a.pocket, a.board), a.apart⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Two hole cards, then the board as dealt: the engine's `From<Vec<Card>>`, checked. -/
def ofList? : List Card → Option Arrangement
  | a :: b :: rest => do ofParts? (← Hole.ofCards? a b) (← Board.ofList? rest)
  | _ => none

/-- The cards, hole low to high, then the board as dealt: the engine's `vec`. -/
def vec (a : Arrangement) : List Card := a.pocket.toHand.cards ++ a.board.toList

def len (a : Arrangement) : Nat := a.vec.length

def get? (a : Arrangement) (i : Nat) : Option Card := a.vec[i]?

def contains (a : Arrangement) (c : Card) : Bool := a.pocket.toHand.contains c || a.board.toHand.contains c

/-- The street the board reaches. -/
def street (a : Arrangement) : Street := a.board.street

/-- The cards revealed on `s`: the hole on preflop, the flop's three, a turn, a river. -/
def revealed (a : Arrangement) (s : Street) : List Card :=
  (a.vec.drop (s.nObserved - s.nRevealed)).take s.nRevealed

/-- Hole, flop, turn and river as sets; a street not dealt is empty. -/
def streets (a : Arrangement) : Vector Hand 4 := #v[.pref, .flop, .turn, .rive].map (Hand.ofList ∘ a.revealed)

/-- Every card seen: the engine's `Hand::from(arrangement)`. -/
def toHand (a : Arrangement) : Hand := a.pocket.toHand.union a.board.toHand

/-- The cards not dealt. -/
def deck (a : Arrangement) : Deck := .ofHand a.toHand.complement

/-- The draws that dealt the board, street by street. -/
def draws (a : Arrangement) : List Action :=
  ([Street.flop, .turn, .rive].filter (·.toNat ≤ a.street.toNat)).map fun s => .draw (Hand.ofList (a.revealed s))

private theorem board_apart_deck (a : Arrangement) : a.board.toHand.overlaps a.deck.toHand = false := by
  rw [overlaps_false, deck, Deck.toHand_ofHand, Hand.toFinset_complement, toHand, Hand.toFinset_union]
  exact disjoint_compl_right_iff.mpr Finset.subset_union_right

/-- At most seven cards are seen. -/
theorem size_toHand_le (a : Arrangement) : a.toHand.size ≤ 7 := by
  have union : a.toHand.size ≤ a.pocket.toHand.size + a.board.toHand.size := by
    simp only [toHand, Hand.size, Hand.toFinset_union]; exact Finset.card_union_le _ _
  have board : a.board.toHand.size = a.board.street.nBoard := by
    rw [Board.toHand, Board.size_hand, Board.length_toList]
  have := a.board.street.nBoard_le
  rw [a.pocket.size_toHand, board] at union; omega

/-- At least forty-five cards are left. -/
theorem le_size_deck (a : Arrangement) : 45 ≤ a.deck.size := by
  have := a.size_toHand_le
  change 45 ≤ a.toHand.complement.size
  rw [Hand.size_complement]; omega

private theorem enough (a : Arrangement) (s : Street) : s.nBoard ≤ a.board.street.nBoard + a.deck.toHand.size := by
  have := a.le_size_deck
  have := s.nBoard_le
  change _ ≤ _ + a.deck.size
  omega

/-- Dealt on to `s` off the deck, lowest cards first, or cut back to it: the engine's `justify`. -/
def justify (a : Arrangement) (s : Street) : Arrangement :=
  ⟨a.pocket, a.board.fill s a.deck.toHand a.board_apart_deck (a.enough s), by
    rw [overlaps_false]
    refine Finset.disjoint_of_subset_right (Board.toFinset_fill_subset _ _ _ _ _) ?_
    rw [Finset.disjoint_union_right, deck, Deck.toHand_ofHand, Hand.toFinset_complement, toHand,
      Hand.toFinset_union]
    exact ⟨a.disjoint, disjoint_compl_right_iff.mpr Finset.subset_union_left⟩⟩

@[simp] theorem street_justify (a : Arrangement) (s : Street) : (a.justify s).street = s :=
  Board.street_fill _ _ _ a.board_apart_deck (a.enough s)

/-- What the cards show their holder, the order forgotten: the engine's `observation`. -/
def observation (a : Arrangement) : Observation :=
  Observation.equivParts.symm ⟨(a.pocket, a.board.toHand), a.board.sized_toHand, a.apart⟩

@[simp] theorem pocket_observation (a : Arrangement) : a.observation.pocket = a.pocket := rfl

@[simp] theorem board_observation (a : Arrangement) : a.observation.board = a.board.toHand := rfl

/-- The hole, then the board low to high: the engine's `From<Observation>`. -/
def ofObservation (o : Observation) : Arrangement :=
  ⟨o.pocket, .ofHand o.board o.sized, by rw [Board.toHand_ofHand]; exact o.overlaps_pocket_board⟩

@[simp] theorem observation_ofObservation (o : Observation) : (ofObservation o).observation = o :=
  Observation.ext rfl (Board.toHand_ofHand _ o.sized)

/-- Every suit relabelled, order kept: the engine's `permute_by`. -/
def permuteBy (a : Arrangement) (p : Permutation) : Arrangement :=
  ⟨p • a.pocket, a.board.permute p, by
    rw [Hole.toHand_smul, Board.toHand_permute, Observation.image_overlaps]; exact a.apart⟩

@[simp] theorem observation_permuteBy (a : Arrangement) (p : Permutation) :
    (a.permuteBy p).observation = p • a.observation :=
  Observation.ext rfl (Board.toHand_permute _ _)

/-- Each part low to high: the engine's `normalize_sorts`. -/
def normalizeSorts (a : Arrangement) : Arrangement := ofObservation a.observation

/-- Suits relabelled to the observation's canonical ones: the engine's `normalize_suits`. -/
def normalizeSuits (a : Arrangement) : Arrangement := a.permuteBy a.observation.relabeling

/-- Canonical suits, then each street low to high: the engine's `canonical`. -/
def canonical (a : Arrangement) : Arrangement :=
  let suited := a.normalizeSuits
  ⟨suited.pocket, suited.board.sortStreets, by rw [Board.toHand_sortStreets]; exact suited.apart⟩

@[simp] theorem observation_canonical (a : Arrangement) :
    a.canonical.observation = a.observation.relabeling • a.observation :=
  (Observation.ext (a := a.canonical.observation) (b := a.normalizeSuits.observation) rfl
    (Board.toHand_sortStreets _)).trans (observation_permuteBy _ _)

instance : ToString Arrangement := ⟨fun a => " ".intercalate (a.vec.map toString)⟩

instance : Repr Arrangement := ⟨fun a _ => toString a⟩

/-- The engine's default: the lowest hole and no board. -/
instance : Inhabited Arrangement :=
  ⟨⟨default, .empty, by
    rw [overlaps_false, Board.toHand_eq, Board.toList_empty, Hand.toFinset_ofList]
    exact Finset.disjoint_empty_right _⟩⟩

end Arrangement

/-- The actor's hole, then the board as dealt, if they share no card: the engine's
`Game::arrangement`. -/
def Game.arrangement? {n : Nat} (g : Game n) : Option Arrangement := Arrangement.ofParts? g.actor.cards g.board

end Nlhe
