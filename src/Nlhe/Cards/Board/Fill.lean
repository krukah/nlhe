import Nlhe.Cards.Board
import Nlhe.Cards.Board.Advance

namespace Nlhe

namespace Board

/-- The board as it stood on street `s`, or as it is if it has not reached `s`: the engine's
`upto`. -/
def
  upto
    (b : Board)
    (s : Street)
  :
    Board
  :=
    ofValid _ (b.nodup_toList.sublist (List.take_sublist _ _)) (b.sized_take s)

@[simp]
theorem
  toList_upto
    (b : Board)
    (s : Street)
  :
    (b.upto s).toList = b.toList.take s.nBoard
  :=
    toList_ofValid _ _ _

/-- The cards of a list, as a set, cover those of any sublist. -/
private theorem
  toFinset_ofList_mono
    {l   : List Card}
    {m   : List Card}
    (sub : ∀ c ∈ l, c ∈ m)
  :
    (Hand.ofList l).toFinset ⊆ (Hand.ofList m).toFinset
  :=
    by
    intro c
    simpa using sub c

/-- Dealt on to street `s` from the lowest cards of `pool`, or cut back to `s`. -/
def
  fill
    (b      : Board)
    (s      : Street)
    (pool   : Hand)
    (fresh  : b.toHand.overlaps pool = false)
    (enough : s.nBoard ≤ b.street.nBoard + pool.size)
  :
    Board
  :=
    if behind : b.street.nBoard ≤ s.nBoard then
      ofValid (b.toList ++ pool.cards.take (s.nBoard - b.street.nBoard))
        (List.nodup_append.mpr ⟨b.nodup_toList, (Hand.nodup_cards _).sublist (List.take_sublist _ _),
          fun c here d there same => by
            have apart : Disjoint b.toHand.toFinset pool.toFinset :=
              not_not.mp ((Hand.overlaps_iff _ _).not.mp (by
                rw [fresh]
                decide))
            rw [toHand_eq, Hand.toFinset_ofList, ← Hand.toFinset_cards] at apart
            exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr here)
              (List.mem_toFinset.mpr (same ▸ List.mem_of_mem_take there))⟩)
        (by
          rw [
            List.length_append,
            List.length_take,
            Hand.length_cards,
            b.length_toList,
            min_eq_left (by omega),
            show b.street.nBoard + (s.nBoard - b.street.nBoard) = s.nBoard by omega,
            Street.ofBoard?_nBoard
          ]
          rfl)
    else b.upto s

/-- A fill holds only the board's cards and the pool's. -/
theorem
  toFinset_fill_subset
    (b    : Board)
    (s    : Street)
    (pool : Hand)
    (fresh)
    (enough)
  :
    (b.fill s pool fresh enough).toHand.toFinset ⊆ b.toHand.toFinset ∪ pool.toFinset
  :=
    by
    unfold fill
    split
    · rw [toHand_eq, toList_ofValid, toHand_eq, ← Hand.toFinset_cards pool]
      intro c mem
      simp only [Hand.toFinset_ofList, List.mem_toFinset, List.mem_append, Finset.mem_union] at mem ⊢
      exact mem.imp id (List.mem_of_mem_take ·)
    · rw [toHand_eq, toHand_eq, toList_upto]
      exact (toFinset_ofList_mono fun c => List.mem_of_mem_take).trans Finset.subset_union_left

theorem
  street_fill
    (b    : Board)
    (s    : Street)
    (pool : Hand)
    (fresh)
    (enough)
  :
    (b.fill s pool fresh enough).street = s
  :=
    by
    apply street_eq
    rw [← Street.ofBoard?_nBoard s]
    congr 1
    unfold fill
    split
    · rw [
        toList_ofValid,
        List.length_append,
        List.length_take,
        Hand.length_cards,
        b.length_toList,
        min_eq_left (by omega),
        show b.street.nBoard + (s.nBoard - b.street.nBoard) = s.nBoard by omega
      ]
    · rw [toList_upto, List.length_take, b.length_toList, min_eq_left (by omega)]

end Board
end Nlhe
