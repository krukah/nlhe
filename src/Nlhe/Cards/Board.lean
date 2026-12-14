import Nlhe.Cards.Hand
import Nlhe.Cards.Street

namespace Nlhe

/-- The community cards in deal order, indexed by street: a board of one, two or six cards does
not exist, and the street is read off the type rather than inferred from a count. -/
structure Board where
  street : Street
  cards : Vector Card street.nBoard

namespace Board

def empty : Board := ⟨.pref, #v[]⟩

def toHand (b : Board) : Hand := Hand.ofList b.cards.toList

/-- Deals the next street's cards onto the board. -/
def deal (b : Board) (s : Street) (hs : b.street.next? = some s) (dealt : Vector Card s.nRevealed) : Board :=
  ⟨s, (b.cards ++ dealt).cast (Street.nBoard_next hs)⟩

/-- The board after dealing `cards`, if the next street takes exactly that many. -/
def advance? (b : Board) (cards : Hand) : Option Board :=
  match hs : b.street.next? with
  | none => none
  | some s =>
    if size : cards.cards.length = s.nRevealed then some (b.deal s hs ⟨cards.cards.toArray, by simpa using size⟩)
    else none

/-- A deal of the right size advances the board to the next street. -/
theorem advance?_some {b : Board} {cards : Hand}
    (fits : (b.street.next?.any fun s => cards.size == s.nRevealed) = true) :
    ∃ b', b.advance? cards = some b' ∧ b.street.next? = some b'.street := by
  unfold advance?
  split
  · next hs => simp [hs] at fits
  · next s hs =>
    split
    · exact ⟨_, rfl, hs⟩
    · next wrong =>
      rw [hs, Option.any_some, beq_iff_eq, ← Hand.length_cards] at fits
      exact absurd fits wrong

instance : ToString Board := ⟨fun b => String.join (b.cards.toList.map toString)⟩

instance : Repr Board := ⟨fun b _ => toString b⟩

instance : Inhabited Board := ⟨empty⟩

end Board
end Nlhe
