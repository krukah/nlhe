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

/-- Terms gathered by infoset: each entry an infoset and terms at its edges. -/
abbrev Terms (I E : Type) := List (I × List (E × ℚ))

/-- One traversal's harvest for a player: the value of the tree traversed, and, gathered by infoset, a term per edge of
each of the player's nodes, the others' reach times what the edge leads to. -/
structure Traversal (I E : Type) where
  value : ℚ
  terms : Terms I E

/-- The terms at an infoset's edge, summed. -/
def tally (terms : Terms I E) (info : I) (edge : E) : ℚ :=
  sum terms fun entry => if entry.1 = info then sum entry.2 fun term => if term.1 = edge then term.2 else 0 else 0

/-- Add `row` to the terms at `info`: into its entry if there is one, else as a new entry. -/
def gather (info : I) (row : List (E × ℚ)) : Terms I E → Terms I E
  | []            => [(info, row)]
  | entry :: rest => if entry.1 = info then (info, row ++ entry.2) :: rest else entry :: gather info row rest

/-- Gather every entry of `more` into `terms`. -/
def merge (terms more : Terms I E) : Terms I E :=
  more.foldl (fun gathered entry => gather entry.1 entry.2 gathered) terms

/-- An infoset's counterfactual value at an edge: the traversal's terms there, summed. -/
def Traversal.counterfactual (traversal : Traversal I E) (info : I) (edge : E) : ℚ :=
  tally traversal.terms info edge

/-- One pass for `player`, weighting each node by the others' reach: the value below, and every counterfactual
term of `player`'s nodes below. -/
def Tree.traverse (rules : Rules I E P) (policy : I → E → ℚ) (player : P) : ℚ → Tree I E P → Traversal I E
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
