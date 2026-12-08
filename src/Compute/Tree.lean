import Compute.Rules
namespace Compute

local notation "ℚ" => Rat

/-- A finite game tree over the rationals: `leaf` pays every player, `roll` is a chance node whose odds are weights
on the edges, normalized as regret matching normalizes regret (so odds that sum to one are themselves), `move` is a
choice at an infoset; only the children at its menu matter. -/
inductive Tree (I E P : Type) where
  | leaf (reward : P → ℚ)
  | roll (odds   : E → ℚ) (child : E → Tree I E P)
  | move (info   : I)       (child : E → Tree I E P)

variable {I E P : Type} [DecidableEq I] [DecidableEq E] [DecidableEq P]

/-- Expected reward to `player` when every player plays `policy`. -/
def Tree.value (rules : Rules I E P) (policy : I → E → ℚ) (player : P) : Tree I E P → ℚ
  | leaf reward     => reward player
  | roll odds child => sum rules.edges       fun e => matching rules.edges odds e * (child e).value rules policy player
  | move info child => sum (rules.menu info) fun e => policy info e               * (child e).value rules policy player

/-- At `player`'s infosets: each edge's value, weighted by the others' reach; here at one `edge` of one `info`. -/
def Tree.counterfactual (rules : Rules I E P) (policy : I → E → ℚ) (player : P) (info : I) (edge : E) :
    ℚ → Tree I E P → ℚ
  | _,     leaf _          => 0
  | reach, roll odds child =>
    sum rules.edges fun e =>
      (child e).counterfactual rules policy player info edge (reach * matching rules.edges odds e)
  | reach, move node child =>
    if rules.player node = player
    then
      (if info = node then reach * (child edge).value rules policy player else 0) +
      sum (rules.menu node) fun e => (child e).counterfactual rules policy player info edge reach
    else
      sum (rules.menu node) fun e => (child e).counterfactual rules policy player info edge (reach * policy node e)

end Compute
