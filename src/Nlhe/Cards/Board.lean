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

def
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

end Board
end Nlhe
