import Nlhe.Cards.Permutation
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
    sizes           : (Street.ofBoard? board'.size).isSome
    apart           : pocket'.toHand.overlaps board' = false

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

/-- Every card seen: the engine's `Hand::from(observation)`. -/
def
  toHand
    (o : Observation)
  :
    Hand
  :=
    o.pocket.toHand.union o.board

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
