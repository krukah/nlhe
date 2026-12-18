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
    cases a with
    | check => simp [act, seat_nextPlayer]
    | fold =>
      simp only [act, seat_nextPlayer, fold, seat_setActor]
      split <;> (try subst_vars) <;> rfl
    | call c | blind c | raise c | shove c =>
      simp only [act, seat_nextPlayer, seat_bet]
      repeat' split
      all_goals
        (try subst_vars)
        rfl
    | draw cards =>
      simp only [act]
      split
      · rfl
      · rw [seat_nextStreet, seat_nextPlayer]
        rfl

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

private theorem
  overlaps_false
    {a : Hand}
    {b : Hand}
  :
    a.overlaps b = false ↔ Disjoint a.toFinset b.toFinset
  :=
    by
    rw [← Bool.not_eq_true, Hand.overlaps_iff, not_not]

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
    cases a <;> simp [Action.isChance] at simple <;> simp only [act, nextPlayer_board]
    · rfl
    · unfold bet allIn
      split <;> rfl
    · unfold bet allIn
      split <;> rfl
    · unfold bet allIn
      split <;> rfl
    · unfold bet allIn
      split <;> rfl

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
    intro i
    rw [cards_act]
    cases chance : a.isChance
    · rw [board_act g a chance]
      exact apart i
    · cases a <;> simp [Action.isChance] at chance
      rename_i cards
      obtain ⟨-, -, within, -⟩ := legal_draw_iff.mp legal
      have sub := (Hand.subset_iff _ _).mp within
      simp only [Game.act]
      split
      · exact apart i
      · rename_i b' advanced
        rw [nextStreet, nextPlayer_board]
        change (g.seat i).cards.toHand.overlaps b'.toHand = false
        rw [Board.toHand_advance? advanced, overlaps_false, Hand.toFinset_union, Finset.disjoint_union_right]
        exact ⟨overlaps_false.mp (apart i), (g.disjoint_deck i).mono_right sub⟩

theorem
  Apart.reachable
    {start   : Game n}
    {g       : Game n}
    (apart   : start.Apart)
    (reach   : Reachable start g)
  :
    g.Apart
  :=
    by
    induction reach with
    | refl => exact apart
    | act _ legal ih => exact ih.act legal

/-- Before the flop no hole meets the board. -/
theorem
  apart_of_board
    {g     : Game n}
    (empty : g.board = .empty)
  :
    g.Apart
  :=
    fun i => by
      rw [
        empty,
        overlaps_false,
        Board.toHand_eq,
        Board.toList_empty,
        Hand.toFinset_ofList
      ]
      exact Finset.disjoint_empty_right _

/-- Every hand reached from the heads-up root keeps each hole off the board. -/
theorem
  apart_of_reachable
    {holes : Vector Hole 2}
    {g     : Game 2}
    (reach : Reachable (rootWith holes) g)
  :
    g.Apart
  :=
    (apart_of_board (by
      unfold rootWith start post
      rw [board_act _ _ rfl, board_act _ _ rfl]
      rfl)).reachable reach

/-- The actor's hole, then the board as dealt: the engine's `Game::arrangement`. -/
def
  arrangement
    (g     : Game n)
    (apart : g.Apart)
  :
    Arrangement
  :=
    Arrangement.equivParts.symm ⟨(g.actor.cards, g.board), apart g.actorIdx⟩

end Game
end Nlhe
