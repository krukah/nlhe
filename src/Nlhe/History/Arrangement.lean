import Nlhe.Cards.Isomorphism
import Nlhe.Table.Game

namespace Nlhe

/-- The engine's `Arrangement`: up to seven cards in the order dealt, hole cards first, then
flop, turn and river. A `Hand` forgets the order; this keeps it. Its model is the list of the
cards dealt so far. -/
structure Arrangement where
  private ofCards ::
  private cards' : List Card
  private short : cards'.length ≤ 7
  deriving DecidableEq

namespace Arrangement

/-- The first seven cards, in order: the engine's `From<Vec<Card>>`. -/
def ofList (cards : List Card) : Arrangement := ⟨cards.take 7, by simp⟩

/-- No cards dealt: the engine's `empty`. -/
def empty : Arrangement := ofList []

/-- The cards dealt, in order: the engine's `vec`. -/
def vec (a : Arrangement) : List Card := a.cards'

theorem length_vec_le (a : Arrangement) : a.vec.length ≤ 7 := a.short

@[simp] theorem vec_ofList (cards : List Card) : (ofList cards).vec = cards.take 7 := rfl

@[simp] theorem ofList_vec (a : Arrangement) : ofList a.vec = a := by
  obtain ⟨cards, short⟩ := a
  simp [ofList, vec, List.take_of_length_le short]

theorem ext {a b : Arrangement} (same : a.vec = b.vec) : a = b := by
  rw [← ofList_vec a, ← ofList_vec b, same]

/-- Arrangements are the lists of at most seven cards. -/
def equivList : Arrangement ≃ {cards : List Card // cards.length ≤ 7} where
  toFun a := ⟨a.vec, a.length_vec_le⟩
  invFun l := ofList l.val
  left_inv := ofList_vec
  right_inv l := Subtype.ext (List.take_of_length_le l.property)

def len (a : Arrangement) : Nat := a.vec.length

def isEmpty (a : Arrangement) : Bool := a.vec.isEmpty

def get? (a : Arrangement) (i : Nat) : Option Card := a.vec[i]?

def contains (a : Arrangement) (c : Card) : Bool := a.vec.contains c

/-- The street the cards dealt reach. -/
def street (a : Arrangement) : Street := (Street.ofBoard? (a.len - 2)).getD .pref

/-- The cards revealed on `s`: the hole on preflop, the flop's three, a turn, a river. -/
def revealed (a : Arrangement) (s : Street) : List Card :=
  (a.vec.drop (s.nObserved - s.nRevealed)).take s.nRevealed

/-- Hole, flop, turn and river as sets; a street not dealt is empty. -/
def streets (a : Arrangement) : Vector Hand 4 := #v[.pref, .flop, .turn, .rive].map (Hand.ofList ∘ a.revealed)

/-- The board, the engine's `public` (a Lean keyword): everything after the hole. -/
def board (a : Arrangement) : List Card := a.vec.drop 2

/-- The hole: the first two cards. -/
def pocket (a : Arrangement) : List Card := a.vec.take 2

/-- The cards not dealt. -/
def deck (a : Arrangement) : Deck := .ofHand (Hand.ofList a.vec).complement

/-- The draws that dealt the board, street by street. -/
def draws (a : Arrangement) : List Action :=
  ([Street.flop, .turn, .rive].filter (·.toNat ≤ a.street.toNat)).map fun s => .draw (Hand.ofList (a.revealed s))

/-- Dealt on to `s`, or cut back to it: more cards come off the deck in its order. -/
def justify (a : Arrangement) (s : Street) : Arrangement :=
  ofList ((a.vec ++ a.deck.toHand.cards).take s.nObserved)

/-- The set the cards make: none when they do not make a hole and a board. -/
def observation? (a : Arrangement) : Option Observation :=
  Observation.ofHands? (Hand.ofList a.pocket) (Hand.ofList a.board)

/-- Pocket then board, each in card order: the engine's `From<Observation>`. -/
def ofObservation (o : Observation) : Arrangement := ofList (o.pocket.toHand.cards ++ o.board.cards)

/-- Every suit relabelled, order kept: the engine's `permute_by`. -/
def permuteBy (a : Arrangement) (p : Permutation) : Arrangement :=
  ⟨a.vec.map fun c => .of c.rank (p.map c.suit), by simpa using a.length_vec_le⟩

@[simp] theorem vec_permuteBy (a : Arrangement) (p : Permutation) :
    (a.permuteBy p).vec = a.vec.map fun c => .of c.rank (p.map c.suit) := rfl

/-- Sorted within the hole and within the board: the engine's `normalize_sorts`. -/
def normalizeSorts (a : Arrangement) : Arrangement := (a.observation?.map ofObservation).getD a

/-- Suits relabelled to the observation's canonical ones: the engine's `normalize_suits`. -/
def normalizeSuits (a : Arrangement) : Arrangement := (a.observation?.map fun o => a.permuteBy o.relabeling).getD a

/-- Canonical suits, then each street sorted: the engine's `canonical`. -/
def canonical (a : Arrangement) : Arrangement :=
  let suited := a.normalizeSuits
  ofList (([Street.pref, .flop, .turn, .rive].filter (·.toNat ≤ suited.street.toNat)).flatMap fun s =>
    (Hand.ofList (suited.revealed s)).cards)

instance : ToString Arrangement := ⟨fun a => " ".intercalate (a.vec.map toString)⟩

instance : Repr Arrangement := ⟨fun a _ => toString a⟩

instance : Inhabited Arrangement := ⟨empty⟩

end Arrangement

/-- The actor's hole, then the board as dealt: the engine's `Game::arrangement`. -/
def Game.arrangement {n : Nat} (g : Game n) : Arrangement :=
  .ofList (g.actor.cards.toHand.cards ++ g.board.cards.toList)

end Nlhe
