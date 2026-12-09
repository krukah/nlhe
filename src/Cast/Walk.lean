import Mccfr.Compute.Lists
import Compute.Solve
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [DecidableEq P]

/-- A walk's value is its tree's, whatever the others' reach. -/
theorem
  walk_value
    (rules  : Rules I E P)
    (policy : I → E → ℚ)
    (player : P)
    (tree   : Tree I E P)
    (reach  : ℚ)
  :
    (tree.walk rules policy player reach).value = tree.value rules policy player
  :=
    by
    induction tree generalizing reach with
    | leaf reward =>
      rfl
    | roll odds child previous =>
      simp [Tree.walk, Tree.value, sum, Function.comp_def, previous]
    | move node child previous =>
      by_cases mine : rules.player node = player
      · simp [Tree.walk, Tree.value, sum, Function.comp_def, mine, previous]
      · simp [Tree.walk, Tree.value, sum, Function.comp_def, mine, previous]

variable
  [DecidableEq I]
  [DecidableEq E]
  {rules  : Rules I E P}
  {policy : I → E → ℚ}
  {player : P}
  {reach  : ℚ}
  {info   : I}
  {edge   : E}

/-- At a leaf, a walk has no counterfactual values. -/
theorem
  counterfactual_walk_leaf
    (reward : P → ℚ)
  :
    ((Tree.leaf reward).walk rules policy player reach).counterfactual info edge = 0
  :=
    rfl

/-- At a chance node, a walk's counterfactual values are its children's, scaled by the odds. -/
theorem
  counterfactual_walk_roll
    (odds  : E → ℚ)
    (child : E → Tree I E P)
  :
    ((Tree.roll odds child).walk rules policy player reach).counterfactual info edge =
    sum rules.edges fun e =>
      ((child e).walk rules policy player (reach * matching rules.edges odds e)).counterfactual info edge
  :=
    by
    simp [Tree.walk, Walk.counterfactual, sum, List.flatMap, List.map_flatten, List.sum_flatten, Function.comp_def]

/-- At a node the player owns, a walk's counterfactual values: the others' reach times what each edge leads to, at
the node's infoset, plus its children's. -/
theorem
  counterfactual_walk_mine
    {node  : I}
    (child : E → Tree I E P)
    (mine  : rules.player node = player)
  :
    ((Tree.move node child).walk rules policy player reach).counterfactual info edge =
    sum (rules.menu node) (fun e => if node = info ∧ e = edge then reach * (child e).value rules policy player else 0) +
    sum (rules.menu node) fun e => ((child e).walk rules policy player reach).counterfactual info edge
  :=
    by
    simp [
      Tree.walk,
      Walk.counterfactual,
      sum,
      List.flatMap,
      List.map_flatten,
      List.sum_flatten,
      Function.comp_def,
      mine,
      walk_value
    ]

/-- At a node the player does not own, a walk's counterfactual values are its children's, scaled by the strategy. -/
theorem
  counterfactual_walk_them
    {node     : I}
    (child    : E → Tree I E P)
    (distinct : rules.player node ≠ player)
  :
    ((Tree.move node child).walk rules policy player reach).counterfactual info edge =
    sum (rules.menu node) fun e => ((child e).walk rules policy player (reach * policy node e)).counterfactual info edge
  :=
    by
    simp [
      Tree.walk,
      Walk.counterfactual,
      sum,
      List.flatMap,
      List.map_flatten,
      List.sum_flatten,
      Function.comp_def,
      distinct
    ]

/-- Each player's walk, picked from the walks listed once per player, is that player's walk. -/
theorem
  pick_walks
    (rules   : Rules I E P)
    (tree    : Tree I E P)
    (policy  : Compute.Table I E)
    (players : List P)
    (player  : P)
  :
    pick rules tree policy (players.map fun player => (player, tree.walk rules policy.get player 1)) player =
    tree.walk rules policy.get player 1
  :=
    by
    induction players with
    | nil =>
      rfl
    | cons head rest previous =>
      by_cases same : player = head
      · simp [pick, same]
      · simpa [pick, List.lookup_cons, beq_false_of_ne same] using previous

end Compute
