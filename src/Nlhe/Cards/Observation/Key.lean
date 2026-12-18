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

/-- A digit fits in one place of base sixteen. -/
theorem
  digit_lt
    (x : Option Rank)
  :
    digit x < 16
  :=
    by
    cases x with
    | none => decide
    | some r => exact Nat.lt_trans (Nat.succ_lt_succ r.toFin.isLt) (by decide)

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

/-- Numbers written in base sixteen agree in their last digit and in the rest. -/
theorem
  eq_and_eq_of_mul_add
    {x    : Nat}
    {y    : Nat}
    {d    : Nat}
    {e    : Nat}
    (lt   : d < 16)
    (lt'  : e < 16)
    (same : x * 16 + d = y * 16 + e)
  :
    x = y ∧ d = e
  :=
    by
    omega

/-- Two suits with as many ranks on a board hold at most two each. -/
theorem
  card_ranksOf_board_le_two
    (o      : Observation)
    {v      : Suit}
    {w      : Suit}
    (apart  : v ≠ w)
    (same   : (o.board.ranksOf v).card = (o.board.ranksOf w).card)
  :
    (o.board.ranksOf v).card ≤ 2
  :=
    by
    have := Hand.card_ranksOf_add_le o.board apart
    have := o.size_board
    have := o.street.nBoard_le
    omega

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
    obtain ⟨same, boardHigh⟩       := eq_and_eq_of_mul_add (digit_lt _) (digit_lt _) same
    obtain ⟨same, pocketHigh⟩      := eq_and_eq_of_mul_add (digit_lt _) (digit_lt _) same
    obtain ⟨same, boardLow⟩        := eq_and_eq_of_mul_add (digit_lt _) (digit_lt _) same
    obtain ⟨same, pocketLow⟩       := eq_and_eq_of_mul_add (digit_lt _) (digit_lt _) same
    obtain ⟨pocketCard, boardCard⟩ := eq_and_eq_of_mul_add (card_ranksOf_lt _ _) (card_ranksOf_lt _ _) same
    have pocketTwo := o.pocket.size_toHand ▸ Hand.card_ranksOf_le o.pocket.toHand v
    have boardTwo  := o.card_ranksOf_board_le_two apart boardCard
    exact ⟨
      Finset.eq_of_card_le_two pocketCard pocketTwo (digit_injective pocketLow) (digit_injective pocketHigh),
      Finset.eq_of_card_le_two boardCard  boardTwo  (digit_injective boardLow)  (digit_injective boardHigh)
    ⟩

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
