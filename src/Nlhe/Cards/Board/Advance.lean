import Nlhe.Cards.Board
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
    unfold advance?
    split
    · next hs => simp [hs] at fits
    · next s hs =>
      rw [hs, Option.any_some, beq_iff_eq] at fits
      simp only [fits, ↓reduceIte]
      have apart : Disjoint b.toHand.toFinset cards.toFinset :=
        not_not.mp ((Hand.overlaps_iff _ _).not.mp (by
          rw [fresh]
          decide))
      have disjoint : ∀ c ∈ b.toList, c ∉ cards.cards := fun c here there => by
        rw [toHand_eq, Hand.toFinset_ofList, ← Hand.toFinset_cards] at apart
        exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr here) (List.mem_toFinset.mpr there)
      have length : (b.toList ++ cards.cards).length = s.nBoard := by
        rw [
          List.length_append,
          b.length_toList,
          Hand.length_cards,
          fits,
          Street.nBoard_next hs
        ]
      have sized : Street.ofBoard? (b.toList ++ cards.cards).length = some s := by
        rw [length, Street.ofBoard?_nBoard]
      have nodup : (b.toList ++ cards.cards).Nodup :=
        List.nodup_append.mpr ⟨b.nodup_toList, Hand.nodup_cards _,
          fun c here d there same => disjoint c here (same ▸ there)⟩
      have some : (Street.ofBoard? (b.toList ++ cards.cards).length).isSome := by
        rw [sized]
        rfl
      refine ⟨ofValid _ nodup some, ?_, ?_⟩
      · unfold deal? ofList?
        split
        · rfl
        · next no => exact absurd ⟨nodup, some⟩ no
      · rw [
          hs,
          street_eq (by
            rw [toList_ofValid]
            exact sized)
        ]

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
