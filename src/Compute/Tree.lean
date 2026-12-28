import Compute.Traversal
namespace Compute

local notation "ℚ" => Rat

/-- A finite game tree over the rationals: `leaf` pays every player, `roll` is a chance node whose odds are weights
on the edges, normalized as regret matching normalizes regret (so odds that sum to one are themselves), `move` is a
choice at an infoset; only the children at its menu matter. -/
inductive
  Tree
    (I : Type)
    (E : Type)
    (P : Type)
  where
  | leaf (reward : P → ℚ)
  | roll (odds   : E → ℚ) (child : E → Tree I E P)
  | move (info   : I)       (child : E → Tree I E P)

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [DecidableEq I]
  [DecidableEq E]
  [DecidableEq P]

/-- Expected reward to `player` when every player plays `policy`. -/
def
  Tree.value
    (rules  : Rules I E P)
    (policy : I → E → ℚ)
    (player : P)
  :
    Tree I E P → ℚ
  | leaf reward     => reward player
  | roll odds child => sum rules.edges       fun e => matching rules.edges odds e * (child e).value rules policy player
  | move info child => sum (rules.menu info) fun e => policy info e               * (child e).value rules policy player

/-- One pass for `player`, weighting each node by the others' reach: the value below, and every counterfactual
term of `player`'s nodes below. -/
def
  Tree.traverse
    (rules  : Rules I E P)
    (policy : I → E → ℚ)
    (player : P)
  :
    ℚ → Tree I E P → Traversal I E
  | _,     leaf reward     => ⟨reward player, []⟩
  | reach, roll odds child =>
    let below := rules.edges.map fun e => (e, (child e).traverse rules policy player (reach * matching rules.edges odds e))
    ⟨sum below fun b => matching rules.edges odds b.1 * b.2.value, below.foldl (fun t b => merge t b.2.terms) []⟩
  | reach, move node child =>
    if rules.player node = player
    then
      let below := (rules.menu node).map fun e => (e, (child e).traverse rules policy player reach)
      ⟨sum below fun b => policy node b.1 * b.2.value,
        gather node (below.map fun b => (b.1, reach * b.2.value)) (below.foldl (fun t b => merge t b.2.terms) [])⟩
    else
      let below := (rules.menu node).map fun e => (e, (child e).traverse rules policy player (reach * policy node e))
      ⟨sum below fun b => policy node b.1 * b.2.value, below.foldl (fun t b => merge t b.2.terms) []⟩

end Compute
