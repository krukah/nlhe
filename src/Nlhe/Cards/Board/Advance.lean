import Nlhe.Cards.Board
import Nlhe.Cards.Board.Cards
import Nlhe.Cards.Board.Street
import Nlhe.Cards.Board.OfList
import Nlhe.Cards.Board.Seq

namespace Nlhe

namespace Board

/-- Cards dealt on in the order given: the engine's `deal`, checked. -/
def
  deal?
    (b     : Board)
    (cards : List Card)
  :
    Option Board
  :=
    ofList? (b.toList ++ cards)

/-- The board after dealing `cards`, if they are new and the next street takes exactly that
many. -/
def
  advance?
    (b     : Board)
    (cards : Hand)
  :
    Option Board
  :=
    match b.street.next? with
    | none => none
    | some s => if cards.size = s.nRevealed then b.deal? cards.cards else none

/-- Cards drawn from a hand the board misses repeat no card. -/
theorem
  nodup_toList_append
    {b     : Board}
    {h     : Hand}
    {l     : List Card}
    (fresh : b.toHand.overlaps h = false)
    (sub   : l.Sublist h.cards)
  :
    (b.toList ++ l).Nodup
  :=
    by
    have apart := Hand.overlaps_eq_false_iff.mp fresh
    rw [toHand_eq, Hand.toFinset_ofList, ← Hand.toFinset_cards] at apart
    refine List.nodup_append.mpr ⟨b.nodup_toList, (Hand.nodup_cards _).sublist sub, fun c here d there same => ?_⟩
    exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr here) (List.mem_toFinset.mpr (same ▸ sub.subset there))

/-- Dealing the next street's count of cards reaches the next street's board size. -/
theorem
  ofBoard?_append_cards
    {b     : Board}
    {s     : Street}
    {cards : Hand}
    (next  : b.street.next? = some s)
    (fits  : cards.size = s.nRevealed)
  :
    Street.ofBoard? (b.toList ++ cards.cards).length = some s
  :=
    by
    rw [
      List.length_append,
      b.length_toList,
      Hand.length_cards,
      fits,
      Street.nBoard_next next,
      Street.ofBoard?_nBoard
    ]

/-- A deal of the next street's size, missing the board, advances it to that street. -/
theorem
  advance?_of_next
    {b     : Board}
    {cards : Hand}
    {s     : Street}
    (next  : b.street.next? = some s)
    (fits  : cards.size = s.nRevealed)
    (fresh : b.toHand.overlaps cards = false)
  :
    ∃ b', b.advance? cards = some b' ∧ b.street.next? = some b'.street
  :=
    by
    have nodup := nodup_toList_append fresh (List.Sublist.refl cards.cards)
    have sized := ofBoard?_append_cards next fits
    have some := Option.isSome_iff_exists.mpr ⟨s, sized⟩
    refine ⟨ofValid _ nodup some, ?_, ?_⟩
    · simp only [advance?, next, fits, ↓reduceIte]
      exact ofList?_of_valid nodup some
    · rw [next, street_ofValid nodup some sized]

/-- A deal of new cards of the right size advances the board to the next street. -/
theorem
  advance?_some
    {b     : Board}
    {cards : Hand}
    (fits  : (b.street.next?.any fun s => cards.size == s.nRevealed) = true)
    (fresh : b.toHand.overlaps cards = false)
  :
    ∃ b', b.advance? cards = some b' ∧ b.street.next? = some b'.street
  :=
    by
    cases next : b.street.next? with
    | none => simp [next] at fits
    | some s =>
      rw [next, Option.any_some, beq_iff_eq] at fits
      simpa only [next] using advance?_of_next next fits fresh

theorem
  sized_take
    (b : Board)
    (s : Street)
  :
    (Street.ofBoard? (b.toList.take s.nBoard).length).isSome
  :=
    by
    rw [List.length_take, b.length_toList]
    rcases le_total s.nBoard b.street.nBoard with le | le
    · rw [min_eq_left le, Street.ofBoard?_nBoard]
      rfl
    · rw [min_eq_right le, Street.ofBoard?_nBoard]
      rfl

/-- An advance adds exactly the cards dealt. -/
theorem
  toHand_advance?
    {b     : Board}
    {b'    : Board}
    {cards : Hand}
    (eq    : b.advance? cards = some b')
  :
    b'.toHand = b.toHand.union cards
  :=
    by
    unfold advance? deal? at eq
    split at eq
    · cases eq
    · split at eq
      · rw [toHand_eq, toList_ofList? eq, toHand_eq]
        apply Hand.toFinset_injective
        simp [Hand.toFinset_ofList, Hand.toFinset_union, Hand.toFinset_cards]
      · cases eq

end Board
end Nlhe
