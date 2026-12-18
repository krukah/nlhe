import Nlhe.Cards.Board
import Nlhe.Cards.Board.Cards
import Nlhe.Cards.Board.Street

namespace Nlhe

namespace Board

/-- A sequence of distinct cards a street shows: the engine's `Board::from(&[Card])`, checked. -/
def
  ofList?
    (l : List Card)
  :
    Option Board
  :=
    if h : l.Nodup ∧ (Street.ofBoard? l.length).isSome then some (ofValid l h.1 h.2) else none

theorem
  ofList?_of_valid
    {l     : List Card}
    (nodup : l.Nodup)
    (sized : (Street.ofBoard? l.length).isSome)
  :
    ofList? l = some (ofValid l nodup sized)
  :=
    dite_eq_left_of_eq_true (eq_true ⟨nodup, sized⟩)

theorem
  toList_ofList?
    {l  : List Card}
    {b  : Board}
    (eq : ofList? l = some b)
  :
    b.toList = l
  :=
    by
    unfold ofList? at eq
    split at eq
    · cases eq
      exact toList_ofValid _ _ _
    · cases eq

/-- Boards are the sequences of distinct cards a street shows. -/
def
  equivList
  :
    Board ≃ {l : List Card // l.Nodup ∧ (Street.ofBoard? l.length).isSome}
  where
    toFun b := ⟨b.toList, b.nodup_toList, b.spec.2.1⟩
    invFun l := ofValid l.val l.property.1 l.property.2
    left_inv _ := ext (toList_ofValid _ _ _)
    right_inv _ := Subtype.ext (toList_ofValid _ _ _)

end Board
end Nlhe
