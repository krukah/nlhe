import Compute.Rules
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [DecidableEq I]
  [DecidableEq E]
  [DecidableEq P]

/-- What CFR accumulates at every infoset: regret, and strategy weight. -/
structure
  Memory
    (I : Type)
    (E : Type)
  where
    regret : Table I E
    weight : Table I E

/-- The strategy CFR plays: regret matching on the regret at every infoset. -/
def
  Memory.currentStrategy
    (rules  : Rules I E P)
    (memory : Memory I E)
  :
    Table I E
  :=
    memory.regret.matching rules

/-- The average strategy: the accumulated weight at every infoset, normalized. -/
def
  Memory.averageStrategy
    (rules  : Rules I E P)
    (memory : Memory I E)
  :
    Table I E
  :=
    memory.weight.matching rules

/-- Add each infoset's instantaneous regret to its regret, and its policy weighted by its own reach to its weight. -/
def
  Memory.update
    (rules  : Rules I E P)
    (memory : Memory I E)
    (policy : Table I E)
    (values : Table I E)
  :
    Memory I E
  where
    regret := rules.tabulate fun info edge =>
      memory.regret.get info edge + instantaneousRegret (rules.menu info) (policy.get info) (values.get info) edge
    weight := rules.tabulate fun info edge =>
      memory.weight.get info edge + reach policy.get (rules.past info) * policy.get info edge

end Compute
