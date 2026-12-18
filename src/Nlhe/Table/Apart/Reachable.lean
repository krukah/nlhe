import Nlhe.Table.Apart
import Nlhe.Table.Apart.Act

namespace Nlhe

namespace Game

variable
  {n : Nat}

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
        Hand.overlaps_eq_false_iff,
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
