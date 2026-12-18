import Nlhe.Cards.Observation
import Nlhe.Cards.Observation.Relabel
import Mathlib.GroupTheory.GroupAction.Defs
import Nlhe.Cards.Hand.RanksOf

namespace Nlhe

namespace Observation

/-- A rank or none, as a digit that sorts none first: the engine orders `Option<Rank>` so. -/
def
  digit
  :
    Option Rank → Nat
  | none => 0
  | some r => r.toFin.val + 1

theorem
  digit_lt
    (x : Option Rank)
  :
    digit x < 14
  :=
    by
    cases x with
    | none => decide
    | some r => exact Nat.succ_lt_succ r.toFin.isLt

theorem
  digit_injective
  :
    Function.Injective digit
  :=
    by
    intro x y same
    cases x <;> cases y <;> simp_all [digit, Rank.toFin_injective.eq_iff, Fin.val_inj]

/-- What a suit holds, as one number in the engine's sort order: pocket and board sizes, then their
lowest ranks, then their highest. -/
def
  stat
    (o : Observation)
    (u : Suit)
  :
    Nat
  :=
    let p := o.pocket.toHand.of u
    let b := o.board.of u
    ((((p.size * 16 + b.size) * 16 + digit p.minRank) * 16 + digit b.minRank) * 16 + digit p.maxRank) * 16 +
      digit b.maxRank

theorem
  stat_smul
    (p : Permutation)
    (o : Observation)
    (u : Suit)
  :
    stat (p • o) (p.map u) = stat o u
  :=
    by
    simp only [
      stat,
      Hand.size_of,
      Hand.minRank_of,
      Hand.maxRank_of,
      pocket_smul,
      Hole.toHand_smul,
      board_smul,
      Permutation.ranksOf_image
    ]

private theorem
  card_ranksOf_lt
    (h : Hand)
    (u : Suit)
  :
    (h.ranksOf u).card < 16
  :=
    lt_of_le_of_lt (Finset.card_le_univ _) (by
      rw [Rank.card]
      decide)

/-- Suits with equal stats hold the same ranks, in the pocket and on the board. -/
theorem
  ranksOf_eq_of_stat
    {o    : Observation}
    {v    : Suit}
    {w    : Suit}
    (same : stat o v = stat o w)
  :
    o.pocket.toHand.ranksOf v = o.pocket.toHand.ranksOf w ∧ o.board.ranksOf v = o.board.ranksOf w
  :=
    by
    rcases eq_or_ne v w with rfl | apart
    · exact ⟨rfl, rfl⟩
    simp only [stat, Hand.size_of, Hand.minRank_of, Hand.maxRank_of] at same
    have := card_ranksOf_lt o.pocket.toHand v
    have := card_ranksOf_lt o.pocket.toHand w
    have := card_ranksOf_lt o.board v
    have := card_ranksOf_lt o.board w
    have := digit_lt (o.pocket.toHand.ranksOf v).min
    have := digit_lt (o.pocket.toHand.ranksOf w).min
    have := digit_lt (o.board.ranksOf v).min
    have := digit_lt (o.board.ranksOf w).min
    have := digit_lt (o.pocket.toHand.ranksOf v).max
    have := digit_lt (o.pocket.toHand.ranksOf w).max
    have := digit_lt (o.board.ranksOf v).max
    have := digit_lt (o.board.ranksOf w).max
    have pocketCard : (o.pocket.toHand.ranksOf v).card = (o.pocket.toHand.ranksOf w).card := by omega
    have boardCard : (o.board.ranksOf v).card = (o.board.ranksOf w).card := by omega
    have pocketLow := digit_injective
      (show digit (o.pocket.toHand.ranksOf v).min = digit (o.pocket.toHand.ranksOf w).min by omega)
    have boardLow := digit_injective (show digit (o.board.ranksOf v).min = digit (o.board.ranksOf w).min by omega)
    have pocketHigh := digit_injective
      (show digit (o.pocket.toHand.ranksOf v).max = digit (o.pocket.toHand.ranksOf w).max by omega)
    have boardHigh := digit_injective (show digit (o.board.ranksOf v).max = digit (o.board.ranksOf w).max by omega)
    refine ⟨Finset.eq_of_card_le_two pocketCard ?_ pocketLow pocketHigh,
      Finset.eq_of_card_le_two boardCard ?_ boardLow boardHigh⟩
    · exact o.pocket.size_toHand ▸ Hand.card_ranksOf_le _ _
    · have := Hand.card_ranksOf_add_le o.board apart
      have := o.size_board
      have := o.street.nBoard_le
      omega

/-- The stat with the suit as tiebreaker: the engine's sort key, now with no ties. -/
def
  key
    (o : Observation)
    (u : Suit)
  :
    Nat
  :=
    stat o u * 4 + u.toFin.val

theorem
  key_injective
    (o : Observation)
  :
    Function.Injective (key o)
  :=
    fun t u same => by
      have := t.toFin.isLt
      have := u.toFin.isLt
      unfold key at same
      exact Suit.toFin_injective (Fin.ext (by omega))

end Observation
end Nlhe
