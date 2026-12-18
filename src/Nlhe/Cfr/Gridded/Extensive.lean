import Mccfr.Game.Zerosum
import Mccfr.Simplex.Pure
import Nlhe.Cfr.Gridded.ZeroSum

/-! The bet-grid game as Mccfr's `Game`: chance rolls the one deal the deck holds, a choice node
moves on its menu, and a terminal pays each seat what it wins. -/

namespace Nlhe

/-- A heads-up node that still has a move: where Mccfr's `Game.move` and `Game.roll` sit. -/
def
  Decision
    (r : Regime)
  :
    Type
  :=
    { x : Node r 2 // x.menu ≠ [] }

/-- A decision's menu is its edges, and it belongs to the seat to act. -/
noncomputable instance
  (r : Regime)
  :
    Info (Decision r) Edge (Fin 2)
  where
    decideI := Classical.decEq _
    menu x := x.val.menu.toFinset
    player x := x.val.game.actorIdx
    nonempty x := List.toFinset_nonempty_iff _ |>.mpr x.property

namespace Node

variable
  {r : Regime}

/-- What a node pays each seat, in chips. -/
def
  reward
    (x    : Node r 2)
    (seat : Fin 2)
  :
    ℝ
  :=
    x.game.payoff seat

/-- One node of the fold into Mccfr's game, given its children. -/
noncomputable def
  extensiveStep
    (x    : Node r 2)
    (kids : (m : Rules.Move x) → _root_.Game (Decision r))
  :
    _root_.Game (Decision r)
  :=
    if h : x.menu = [] then .leaf x.reward
    else if x.game.mustDeal then
      .roll (Simplex.pure Edge.draw) fun e => if m : e ∈ x.menu then kids ⟨e, m⟩ else .leaf 0
    else .move ⟨x, h⟩ fun a => kids ⟨a.val, List.mem_toFinset.mp a.property⟩

/-- The bet-grid game below a node, as Mccfr's game. -/
noncomputable def
  extensive
    (x : Node r 2)
  :
    _root_.Game (Decision r)
  :=
    (Tree.full x).fold (β := fun _ => _root_.Game (Decision r)) extensiveStep

theorem
  sum_reward
    {x     : Node r 2}
    (reach : Rules.Reachable (Node.root r) x)
  :
    ∑ seat, x.reward seat = 0
  :=
    by
    simp only [reward]
    rw [← Int.cast_sum, zero_sum reach]
    simp

/-- A node whose children are zero-sum folds to a zero-sum game. -/
private theorem
  zerosum_extensiveStep
    {x     : Node r 2}
    {kids  : (m : Rules.Move x) → _root_.Game (Decision r)}
    (reach : Rules.Reachable (Node.root r) x)
    (below : ∀ m, (kids m).Zerosum)
  :
    (extensiveStep x kids).Zerosum
  :=
    by
    unfold extensiveStep
    split_ifs
    · exact sum_reward reach
    · intro e
      beta_reduce
      split
      · exact below _
      · simp [_root_.Game.Leaves]
    · exact fun _ => below _

private theorem
  leaves_fold
    {x     : Node r 2}
    (t     : Tree x)
    (reach : Rules.Reachable (Node.root r) x)
  :
    (t.fold (β := fun _ => _root_.Game (Decision r)) extensiveStep).Zerosum
  :=
    by
    induction t with
    | node x kids ih =>
      simp only [Tree.fold]
      exact zerosum_extensiveStep reach fun m => ih m (.step _ reach)

/-- What one seat wins the other loses, in the bet-grid game from the root. -/
theorem
  zerosum_extensive
  :
    (extensive (Node.root r)).Zerosum
  :=
    leaves_fold _ .refl

end Node
end Nlhe
