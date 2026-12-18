import Nlhe.Cards.Board

namespace Nlhe

namespace Board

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

end Board
end Nlhe
