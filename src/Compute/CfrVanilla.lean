import Compute.Memory
import Compute.Tree
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [DecidableEq I]
  [DecidableEq E]
  [DecidableEq P]

/-- The traversal for the player who acts at an infoset, from the list traversed once per player, traversed afresh if
missing. -/
def
  pick
    (rules      : Rules I E P)
    (tree       : Tree I E P)
    (policy     : Table I E)
    (traversals : List (P × Traversal I E))
    (player     : P)
  :
    Traversal I E
  :=
    match traversals.lookup player with
    | some traversal => traversal
    | none      => tree.traverse rules policy.get player 1

/-- The values CFR feeds each infoset: its counterfactual values for the player who acts there, from the root, one
traversal per player. -/
def
  counterfactualTable
    (rules  : Rules I E P)
    (tree   : Tree I E P)
    (policy : Table I E)
  :
    Table I E
  :=
    let traversals := rules.players.map fun player => (player, tree.traverse rules policy.get player 1)
    rules.tabulate fun info edge => (pick rules tree policy traversals (rules.player info)).counterfactual info edge

/-- One vanilla CFR epoch: traverse the tree under the current strategy, then update. -/
def
  cfrVanillaStep
    (rules  : Rules I E P)
    (tree   : Tree I E P)
    (memory : Memory I E)
  :
    Memory I E
  :=
    memory.update rules (memory.currentStrategy rules) (counterfactualTable rules tree (memory.currentStrategy rules))

/-- Memory after `epochs` vanilla CFR epochs from empty. -/
def
  cfrVanilla
    (rules : Rules I E P)
    (tree  : Tree I E P)
  :
    Nat → Memory I E
  | 0     => { regret := [], weight := [] }
  | t + 1 => cfrVanillaStep rules tree (cfrVanilla rules tree t)

end Compute
