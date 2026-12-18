import Nlhe.Cards.Permutation
import Nlhe.Cards.Permutation.Group
import Nlhe.Cards.Permutation.Image
import Nlhe.Cards.HandIterator
import Nlhe.Cards.HandIterator.Of
import Nlhe.Cards.Street
import Nlhe.Cards.Hole

namespace Nlhe

/-- What one player sees: a hole and a board the size of some street's, none shared. Laid out as
in the engine, two `Hand` words, the first a `Hole`; the invariants the engine asserts in debug
builds are carried here as proofs. -/
structure
  Observation
  where
    mk ::
    private pocket' : Hole
    private board'  : Hand
    sizes   : (Street.ofBoard? board'.size).isSome
    apart   : pocket'.toHand.overlaps board' = false

namespace Observation

/-- The engine's `observation.pocket()`. -/
def
  pocket
    (o : Observation)
  :
    Hole
  :=
    o.pocket'

/-- The public cards: the engine's `observation.public()` (`public` is a Lean keyword). -/
def
  board
    (o : Observation)
  :
    Hand
  :=
    o.board'

/-- The street the board is on: the engine's `observation.street()`. -/
def
  street
    (o : Observation)
  :
    Street
  :=
    (Street.ofBoard? o.board.size).get o.sizes

theorem
  size_board
    (o : Observation)
  :
    o.board.size = o.street.nBoard
  :=
    (Street.nBoard_of_ofBoard? (Option.some_get o.sizes).symm).symm

theorem
  disjoint
    (o : Observation)
  :
    Disjoint o.pocket.toHand.toFinset o.board.toFinset
  :=
    by
    have := o.apart
    rw [← Bool.not_eq_true, Hand.overlaps_iff, not_not] at this
    exact this

@[ext]
theorem
  ext
    {a      : Observation}
    {b      : Observation}
    (pocket : a.pocket = b.pocket)
    (board  : a.board = b.board)
  :
    a = b
  :=
    by
    cases a
    cases b
    simp_all [Observation.pocket, Observation.board]

instance
  :
    DecidableEq Observation
  :=
    fun a b =>
      if same : a.pocket = b.pocket ∧ a.board = b.board then isTrue (ext same.1 same.2)
      else isFalse fun eq => same (eq ▸ ⟨rfl, rfl⟩)

/-- A hole and a board of a street's size, apart. -/
def
  ofHole?
    (pocket : Hole)
    (board  : Hand)
  :
    Option Observation
  :=
    if valid : (Street.ofBoard? board.size).isSome ∧ pocket.toHand.overlaps board = false then
      some ⟨pocket, board, valid.1, valid.2⟩
    else none

theorem
  sized
    (o : Observation)
  :
    (Street.ofBoard? o.board.size).isSome
  :=
    o.sizes

theorem
  overlaps_pocket_board
    (o : Observation)
  :
    o.pocket.toHand.overlaps o.board = false
  :=
    o.apart

@[simp]
theorem
  ofHole?_pocket_board
    (o : Observation)
  :
    ofHole? o.pocket o.board = some o
  :=
    by
    simp [
      ofHole?,
      o.sizes,
      o.apart,
      Observation.pocket,
      Observation.board
    ]

theorem
  ofHole?_some
    {pocket : Hole}
    {board  : Hand}
    {o      : Observation}
    (eq     : ofHole? pocket board = some o)
  :
    o.pocket = pocket ∧ o.board = board
  :=
    by
    unfold ofHole? at eq
    split at eq
    · cases eq
      exact ⟨rfl, rfl⟩
    · cases eq

/-- The engine's `Observation::from((pocket, board))`, checking what it asserts. -/
def
  ofHands?
    (pocket : Hand)
    (board  : Hand)
  :
    Option Observation
  :=
    (Hole.ofHand? pocket).bind (ofHole? · board)

/-- Observations are a hole and a board of a street's size, apart. -/
def
  equivParts
  :
    Observation ≃
      {x : Hole × Hand // (Street.ofBoard? x.2.size).isSome ∧ x.1.toHand.overlaps x.2 = false}
  where
    toFun o := ⟨(o.pocket, o.board), o.sizes, o.apart⟩
    invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl

/-- For proofs only. -/
noncomputable instance
  :
    Fintype Observation
  :=
    Fintype.ofEquiv _ equivParts.symm

/-- Every card seen: the engine's `Hand::from(observation)`. -/
def
  toHand
    (o : Observation)
  :
    Hand
  :=
    o.pocket.toHand.union o.board

/-- Reads `"AsKh~Td9c2s"`, pocket then board. -/
def
  parse?
    (s : String)
  :
    Option Observation
  :=
    match s.splitOn "~" with
    | [pocket       ] => do ofHands? (← Hand.parse? pocket) .empty
    | [pocket, board] => do ofHands? (← Hand.parse? pocket) (← Hand.parse? board)
    | _ => none

/-- A pocket before the flop. -/
instance
  :
    Inhabited Observation
  :=
    ⟨⟨default, .empty, by
      simp
      rfl,
      by
        rw [← Bool.not_eq_true, Hand.overlaps_iff, Hand.toFinset_empty, not_not]
        exact Finset.disjoint_empty_right _⟩⟩

instance
  :
    ToString Observation
  :=
    ⟨fun o => s!"{o.pocket}~{o.board}"⟩

instance
  :
    Repr Observation
  :=
    ⟨fun o _ => toString o⟩

end Observation
end Nlhe
