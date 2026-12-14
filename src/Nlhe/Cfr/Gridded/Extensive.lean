import Mccfr.Game.Zerosum
import Mccfr.Simplex.Pure
import Nlhe.Cfr.Gridded.ZeroSum

/-! The bet-grid game as Mccfr's `Game`: chance rolls the one deal the deck holds, a choice node
moves on its menu, and a terminal pays each seat what it wins. -/

namespace Nlhe

/-- A heads-up node that still has a move: where Mccfr's `Game.move` and `Game.roll` sit. -/
def Decision (r : Regime) : Type := { x : Node r 2 // x.menu ≠ [] }

/-- A decision's menu is its edges, and it belongs to the seat to act. -/
noncomputable instance (r : Regime) : Info (Decision r) Edge (Fin 2) where
  menu x := x.val.menu.toFinset
  player x := x.val.game.actorIdx
  nonempty x := List.toFinset_nonempty_iff _ |>.mpr x.property

namespace Node

variable {r : Regime}

/-- What a node pays each seat, in chips. -/
def reward (x : Node r 2) (seat : Fin 2) : ℝ := x.game.payoff seat

/-- One node of the fold into Mccfr's game, given its children. -/
noncomputable def extensiveStep (x : Node r 2) (kids : (m : Rules.Move x) → _root_.Game (Decision r)) :
    _root_.Game (Decision r) :=
  if h : x.menu = [] then .leaf x.reward
  else if x.game.mustDeal then
    .roll (Simplex.pure Edge.draw) fun e => if m : e ∈ x.menu then kids ⟨e, m⟩ else .leaf 0
  else .move ⟨x, h⟩ fun a => kids ⟨a.val, List.mem_toFinset.mp a.property⟩

/-- The bet-grid game below a node, as Mccfr's game. -/
noncomputable def extensive (x : Node r 2) : _root_.Game (Decision r) :=
  (Tree.full x).fold (β := fun _ => _root_.Game (Decision r)) extensiveStep

theorem sum_payoff (g : Game 2) :
    ∑ seat : Fin 2, (g.payoff seat : ℝ) = ((g.settlements.map Settlement.won).sum : Int) := by
  have len : g.settlements.length = 2 := by
    simp [Game.settlements, Showdown.settle, Showdown.run_length, Game.ledger]
  match h : g.settlements, len with
  | [a, b], _ => simp [Game.payoff, h]

theorem sum_reward {x : Node r 2} (reach : Rules.Reachable (Node.root r) x) : ∑ seat, x.reward seat = 0 := by
  simp only [reward]
  rw [sum_payoff, zero_sum reach]; simp

private theorem leaves_fold {x : Node r 2} (t : Tree x) (reach : Rules.Reachable (Node.root r) x) :
    (t.fold (β := fun _ => _root_.Game (Decision r)) extensiveStep).Zerosum := by
  induction t with
  | node x kids ih =>
    simp only [Tree.fold]
    unfold extensiveStep
    split
    · exact sum_reward reach
    split
    · intro e
      beta_reduce
      split
      · exact ih _ (.step _ reach)
      · simp [_root_.Game.Leaves]
    · intro a
      exact ih _ (.step _ reach)

/-- What one seat wins the other loses, in the bet-grid game from the root. -/
theorem zerosum_extensive : (extensive (Node.root r)).Zerosum :=
  leaves_fold _ .refl

end Node
end Nlhe
