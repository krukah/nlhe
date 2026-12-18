import Nlhe.Table.Covered
import Nlhe.Table.Reachable
import Nlhe.Table.Sound
import Nlhe.Table.Fair.Street
import Nlhe.Table.Fair
import Nlhe.Table.Fair.Bet
import Nlhe.Table.Fair.Fold
import Nlhe.Table.Game.Seats
import Nlhe.History.Arrangement
import Nlhe.History.Arrangement.Deck
import Nlhe.History.Arrangement.Parts

/-!
# Holes and the board

Play never changes a seat's hole, and a legal draw comes off the deck, which holds no seat's card.
So from a root whose board is empty, every reachable hand keeps each hole apart from the board.
-/

namespace Nlhe
namespace Game

variable
  {n : Nat}

theorem
  cards_fold
    (g : Game n)
    (i : Fin n)
  :
    (g.fold.seat i).cards = (g.seat i).cards
  :=
    by
    simp only [fold, seat_setActor]
    split <;> (try subst_vars) <;> rfl

theorem
  cards_bet
    (g     : Game n)
    (chips : Chips)
    (i     : Fin n)
  :
    ((g.bet chips).seat i).cards = (g.seat i).cards
  :=
    by
    simp only [seat_bet]
    repeat' split
    all_goals
      (try subst_vars)
      rfl

theorem
  cards_draw
    (g     : Game n)
    (cards : Hand)
    (i     : Fin n)
  :
    ((g.act (.draw cards)).seat i).cards = (g.seat i).cards
  :=
    by
    simp only [act]
    split
    · rfl
    · rw [seat_nextStreet, seat_nextPlayer]
      rfl

/-- No action changes a seat's hole. -/
@[simp]
theorem
  cards_act
    (g : Game n)
    (a : Action)
    (i : Fin n)
  :
    ((g.act a).seat i).cards = (g.seat i).cards
  :=
    by
    cases a
    case draw cards => exact g.cards_draw cards i
    all_goals simp [act, seat_nextPlayer, cards_fold, cards_bet]

/-- Holes are what they were at the start. -/
theorem
  Reachable.cards
    {start   : Game n}
    {g       : Game n}
    (reach   : Reachable start g)
    (i       : Fin n)
  :
    (g.seat i).cards = (start.seat i).cards
  :=
    by
    induction reach with
    | refl => rfl
    | act _ _ ih => rw [cards_act, ih]

/-- Every hole is apart from the board. -/
def
  Apart
    (g : Game n)
  :
    Prop
  :=
    ∀ i, (g.seat i).cards.toHand.overlaps g.board.toHand = false

/-- Each seat's cards are counted out of the deck. -/
private theorem
  subset_foldl
    (seats : List Seat)
    (init  : Hand)
  :
    init.toFinset ⊆ (seats.foldl (fun h s => h.union s.cards.toHand) init).toFinset ∧
      ∀ s ∈ seats, s.cards.toHand.toFinset ⊆ (seats.foldl (fun h s => h.union s.cards.toHand) init).toFinset
  :=
    by
    induction seats generalizing init with
    | nil => simp
    | cons s rest ih =>
      obtain ⟨keep, each⟩ := ih (init.union s.cards.toHand)
      refine ⟨fun c held => keep (by simp [held]), fun t mem => ?_⟩
      rcases List.mem_cons.mp mem with rfl | mem
      · exact fun c held => keep (by simp [held])
      · exact each t mem

theorem
  disjoint_deck
    (g : Game n)
    (i : Fin n)
  :
    Disjoint (g.seat i).cards.toHand.toFinset g.deck.toHand.toFinset
  :=
    by
    rw [deck, Deck.toHand_ofHand, Hand.toFinset_complement]
    exact disjoint_compl_right_iff.mpr ((subset_foldl _ _).2 _ (g.seat_mem i))

theorem
  board_bet
    (g     : Game n)
    (chips : Chips)
  :
    (g.bet chips).board = g.board
  :=
    by
    unfold bet allIn
    split <;> rfl

/-- Only a draw moves the board. -/
theorem
  board_act
    (g      : Game n)
    (a      : Action)
    (simple : a.isChance = false)
  :
    (g.act a).board = g.board
  :=
    by
    cases a <;> simp [Action.isChance] at simple <;> simp only [act, nextPlayer_board, board_bet]
    rfl

/-- A deal comes off the deck, which holds no hole, so the holes stay apart from the board. -/
theorem
  Apart.act_draw
    {g      : Game n}
    (apart  : g.Apart)
    {cards  : Hand}
    (within : cards.subset g.deck.toHand = true)
  :
    (g.act (.draw cards)).Apart
  :=
    by
    intro i
    rw [cards_act]
    have sub := (Hand.subset_iff _ _).mp within
    simp only [Game.act]
    split
    · exact apart i
    · rename_i b' advanced
      rw [nextStreet, nextPlayer_board]
      change (g.seat i).cards.toHand.overlaps b'.toHand = false
      rw [
        Board.toHand_advance? advanced,
        Hand.overlaps_eq_false_iff,
        Hand.toFinset_union,
        Finset.disjoint_union_right
      ]
      exact ⟨Hand.overlaps_eq_false_iff.mp (apart i), (g.disjoint_deck i).mono_right sub⟩

theorem
  Apart.act
    {g     : Game n}
    (apart : g.Apart)
    {a     : Action}
    (legal : g.Legal a)
  :
    (g.act a).Apart
  :=
    by
    cases chance : a.isChance
    · intro i
      rw [cards_act, board_act g a chance]
      exact apart i
    · cases a <;> simp [Action.isChance] at chance
      exact apart.act_draw (legal_draw_iff.mp legal).2.2.1

end Game
end Nlhe
