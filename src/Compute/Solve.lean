import Compute.Tree
namespace Compute

variable {I E P : Type} [DecidableEq I] [DecidableEq E] [DecidableEq P]

/-- What CFR accumulates at every infoset: regret, and strategy weight. -/
structure Memory (I E : Type) where
  regret : Table I E
  weight : Table I E

/-- The strategy CFR plays: regret matching on the regret at every infoset. -/
def Memory.current (rules : Rules I E P) (memory : Memory I E) : Table I E :=
  rules.tabulate fun info => matching (rules.menu info) (memory.regret.get info)

/-- The average strategy: the accumulated weight at every infoset, normalized. -/
def Memory.average (rules : Rules I E P) (memory : Memory I E) : Table I E :=
  rules.tabulate fun info => matching (rules.menu info) (memory.weight.get info)

/-- The values CFR feeds each infoset: its counterfactual values for the player who acts there, from the root. -/
def flow (rules : Rules I E P) (tree : Tree I E P) (policy : Table I E) : Table I E :=
  rules.tabulate fun info edge => tree.counterfactual rules policy.get (rules.player info) info edge 1

/-- Add each infoset's gain to its regret, and its policy weighted by its own reach to its weight. -/
def Memory.update (rules : Rules I E P) (memory : Memory I E) (policy : Table I E) (values : Table I E) :
    Memory I E where
  regret := rules.tabulate fun info edge =>
    memory.regret.get info edge + gain (rules.menu info) (policy.get info) (values.get info) edge
  weight := rules.tabulate fun info edge =>
    memory.weight.get info edge + reach policy.get (rules.past info) * policy.get info edge

/-- One vanilla CFR epoch: walk the tree under the current strategy, then update. -/
def step (rules : Rules I E P) (tree : Tree I E P) (memory : Memory I E) : Memory I E :=
  memory.update rules (memory.current rules) (flow rules tree (memory.current rules))

/-- Memory after `epochs` vanilla CFR epochs from empty. -/
def solve (rules : Rules I E P) (tree : Tree I E P) : Nat → Memory I E
  | 0     => { regret := [], weight := [] }
  | t + 1 => step rules tree (solve rules tree t)

end Compute
