import Nlhe.Cards.HandSeq
import Nlhe.Cards.Permutation
import Nlhe.Cards.Street

namespace Nlhe

/-- The community cards, laid out as the engine's `Board(HandSeq)`: a `HandSeq`, the set as a
`Hand` word and the deal order as a `Lehmer` byte, of as many cards as a street shows. -/
structure
  Board
  where
    ofSeq ::
    seq   : HandSeq
    sized : (Street.ofBoard? seq.toHand.size).isSome
  deriving DecidableEq

namespace Board

private def
  hand
    (b : Board)
  :
    Hand
  :=
    b.seq.toHand

private theorem
  short
    {l     : List Card}
    (sized : (Street.ofBoard? l.length).isSome)
  :
    l.length ≤ 5
  :=
    by
    obtain ⟨s, eq⟩ := Option.isSome_iff_exists.mp sized
    rw [← Street.nBoard_of_ofBoard? eq]
    exact s.nBoard_le

/-- The board as a sequence of size `0`, `3`, `4` or `5` is a board. -/
def
  ofValid
    (l     : List Card)
    (nodup : l.Nodup)
    (sized : (Street.ofBoard? l.length).isSome)
  :
    Board
  :=
    ⟨.ofList l nodup (short sized), by
      rw [← HandSeq.length_toList, HandSeq.toList_ofList]
      exact sized⟩

/-- The cards in deal order: the engine's `cards()`. -/
def
  toList
    (b : Board)
  :
    List Card
  :=
    b.seq.toList

theorem
  toList_ofValid
    (l     : List Card)
    (nodup : l.Nodup)
    (sized : (Street.ofBoard? l.length).isSome)
  :
    (ofValid l nodup sized).toList = l
  :=
    HandSeq.toList_ofList l nodup (short sized)

theorem
  spec
    (b : Board)
  :
    b.toList.Nodup ∧ (Street.ofBoard? b.toList.length).isSome ∧
      b.hand = .ofList b.toList
  :=
    ⟨b.seq.nodup_toList, by
      rw [toList, HandSeq.length_toList]
      exact b.sized, b.seq.toHand_eq⟩

theorem
  nodup_toList
    (b : Board)
  :
    b.toList.Nodup
  :=
    b.spec.1

theorem
  ext
    {a    : Board}
    {b    : Board}
    (same : a.toList = b.toList)
  :
    a = b
  :=
    by
    obtain ⟨a, _⟩ := a
    obtain ⟨b, _⟩ := b
    have : a = b := HandSeq.equivList.injective (Subtype.ext same)
    subst this
    rfl

theorem
  size_hand
    (b : Board)
  :
    b.hand.size = b.toList.length
  :=
    by
    rw [hand, toList, HandSeq.length_toList]

/-- The street the board shows, read off the popcount of its word: the engine's `street()`. -/
def
  street
    (b : Board)
  :
    Street
  :=
    (Street.ofBoard? b.hand.size).get (by
      rw [size_hand]
      exact b.spec.2.1)

theorem
  street_eq
    {b  : Board}
    {s  : Street}
    (eq : Street.ofBoard? b.toList.length = some s)
  :
    b.street = s
  :=
    by
    have eq' : Street.ofBoard? b.hand.size = some s := by
      rw [size_hand]
      exact eq
    exact (Option.eq_some_iff_get_eq.mp eq').2

theorem
  street_ofValid
    {l     : List Card}
    {s     : Street}
    (nodup : l.Nodup)
    (sized : (Street.ofBoard? l.length).isSome)
    (eq    : Street.ofBoard? l.length = some s)
  :
    (ofValid l nodup sized).street = s
  :=
    by
    apply street_eq
    rw [toList_ofValid]
    exact eq

theorem
  length_toList
    (b : Board)
  :
    b.toList.length = b.street.nBoard
  :=
    by
    rw [← size_hand]
    exact (Street.nBoard_of_ofBoard? (Option.some_get _).symm).symm

/-- The cards in deal order, as many as the street shows. -/
def
  cards
    (b : Board)
  :
    Vector Card b.street.nBoard
  :=
    ⟨b.toList.toArray, by simpa using b.length_toList⟩

/-- The cards as a set: the engine's `Hand::from(board)`, a field read. -/
def
  toHand
    (b : Board)
  :
    Hand
  :=
    b.hand

theorem
  toHand_eq
    (b : Board)
  :
    b.toHand = .ofList b.toList
  :=
    b.spec.2.2

instance
  :
    ToString Board
  :=
    ⟨fun b => " ".intercalate (b.toList.map toString)⟩

instance
  :
    Repr Board
  :=
    ⟨fun b _ => toString b⟩

end Board
end Nlhe
