import Compute.Tree
namespace Compute

variable {I E P : Type} [DecidableEq I] [DecidableEq E] [DecidableEq P]

/-- What CFR accumulates at every infoset: regret, and strategy weight. -/
structure Memory (I E : Type) where
  regret : Table I E
  weight : Table I E

/-- The strategy CFR plays: regret matching on the regret at every infoset. -/
def Memory.currentStrategy (rules : Rules I E P) (memory : Memory I E) : Table I E :=
  memory.regret.matching rules

/-- The average strategy: the accumulated weight at every infoset, normalized. -/
def Memory.averageStrategy (rules : Rules I E P) (memory : Memory I E) : Table I E :=
  memory.weight.matching rules

/-- The traversal for the player who acts at an infoset, from the list traversed once per player, traversed afresh if
missing. -/
def pick (rules : Rules I E P) (tree : Tree I E P) (policy : Table I E) (traversals : List (P × Traversal I E)) (player : P) :
    Traversal I E :=
  match traversals.lookup player with
  | some traversal => traversal
  | none      => tree.traverse rules policy.get player 1

/-- The values CFR feeds each infoset: its counterfactual values for the player who acts there, from the root, one
traversal per player. -/
def counterfactualTable (rules : Rules I E P) (tree : Tree I E P) (policy : Table I E) : Table I E :=
  let traversals := rules.players.map fun player => (player, tree.traverse rules policy.get player 1)
  rules.tabulate fun info edge => (pick rules tree policy traversals (rules.player info)).counterfactual info edge

/-- Add each infoset's instantaneous regret to its regret, and its policy weighted by its own reach to its weight. -/
def Memory.update (rules : Rules I E P) (memory : Memory I E) (policy : Table I E) (values : Table I E) :
    Memory I E where
  regret := rules.tabulate fun info edge =>
    memory.regret.get info edge + instantaneousRegret (rules.menu info) (policy.get info) (values.get info) edge
  weight := rules.tabulate fun info edge =>
    memory.weight.get info edge + reach policy.get (rules.past info) * policy.get info edge

/-- One vanilla CFR epoch: traverse the tree under the current strategy, then update. -/
def cfrVanillaStep (rules : Rules I E P) (tree : Tree I E P) (memory : Memory I E) : Memory I E :=
  memory.update rules (memory.currentStrategy rules) (counterfactualTable rules tree (memory.currentStrategy rules))

/-- Memory after `epochs` vanilla CFR epochs from empty. -/
def cfrVanilla (rules : Rules I E P) (tree : Tree I E P) : Nat → Memory I E
  | 0     => { regret := [], weight := [] }
  | t + 1 => cfrVanillaStep rules tree (cfrVanilla rules tree t)

end Compute
