import Mccfr.Compute.Lists
import Compute.CfrVanilla
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [DecidableEq P]
  [DecidableEq I]

/-- A traversal's value is its tree's, whatever the others' reach. -/
theorem
  traverse_value
    (rules  : Rules I E P)
    (policy : I → E → ℚ)
    (player : P)
    (tree   : Tree I E P)
    (reach  : ℚ)
  :
    (tree.traverse rules policy player reach).value = tree.value rules policy player
  :=
    by
    induction tree generalizing reach with
    | leaf reward =>
      rfl
    | roll odds child previous =>
      simp [
        Tree.traverse,
        Tree.value,
        sum,
        Function.comp_def,
        previous
      ]
    | move node child previous =>
      by_cases mine : rules.player node = player
      · simp [
          Tree.traverse,
          Tree.value,
          sum,
          Function.comp_def,
          mine,
          previous
        ]
      · simp [
          Tree.traverse,
          Tree.value,
          sum,
          Function.comp_def,
          mine,
          previous
        ]

variable
  [DecidableEq E]
  {rules  : Rules I E P}
  {policy : I → E → ℚ}
  {player : P}
  {reach  : ℚ}
  {info   : I}
  {edge   : E}

/-- No terms tally to nothing. -/
theorem
  tally_nil
  :
    tally ([] : Terms I E) info edge = 0
  :=
    rfl

/-- Gathering a row at `node` adds the row's terms at `node`'s edges to the tally. -/
theorem
  tally_gather
    (node  : I)
    (row   : List (E × ℚ))
    (terms : Terms I E)
  :
    tally (gather node row terms) info edge =
    (if node = info then sum row fun term => if term.1 = edge then term.2 else 0 else 0) + tally terms info edge
  :=
    by
    induction terms with
    | nil =>
      simp [gather, tally, sum]
    | cons entry rest previous =>
      by_cases same : entry.1 = node
      · simp only [
          gather,
          same,
          tally,
          sum,
          List.map_cons,
          List.sum_cons,
          List.map_append,
          List.sum_append,
          ite_true
        ]
        split_ifs
        · ring
        · ring
      · simp only [
          gather,
          same,
          tally,
          sum,
          List.map_cons,
          List.sum_cons,
          ite_false
        ] at previous ⊢
        rw [previous]
        ring

/-- Merging terms adds their tallies. -/
theorem
  tally_merge
    (terms : Terms I E)
    (more  : Terms I E)
  :
    tally (merge terms more) info edge = tally terms info edge + tally more info edge
  :=
    by
    induction more generalizing terms with
    | nil =>
      simp [merge, tally, sum]
    | cons entry rest previous =>
      have step := previous (gather entry.1 entry.2 terms)
      simp only [merge, List.foldl_cons] at step ⊢
      rw [
        step,
        tally_gather
      ]
      simp only [tally, sum, List.map_cons, List.sum_cons]
      ring

/-- The children's terms, merged, tally to the children's tallies, summed. -/
theorem
  tally_foldl
    {B     : Type}
    (below : List B)
    (part  : B → Terms I E)
    (terms : Terms I E)
  :
    tally (below.foldl (fun gathered b => merge gathered (part b)) terms) info edge =
    tally terms info edge + sum below fun b => tally (part b) info edge
  :=
    by
    induction below generalizing terms with
    | nil =>
      simp [sum]
    | cons head rest previous =>
      simp only [
        List.foldl_cons,
        previous,
        tally_merge,
        sum,
        List.map_cons,
        List.sum_cons
      ]
      ring

/-- At a chance node, a traversal's counterfactual values are its children's, scaled by the odds. -/
theorem
  counterfactual_traverse_roll
    (odds  : E → ℚ)
    (child : E → Tree I E P)
  :
    ((Tree.roll odds child).traverse rules policy player reach).counterfactual info edge =
    sum rules.edges fun e =>
      ((child e).traverse rules policy player (reach * matching rules.edges odds e)).counterfactual info edge
  :=
    by
    simp [
      Tree.traverse,
      Traversal.counterfactual,
      tally_foldl,
      tally_nil,
      sum,
      Function.comp_def
    ]

/-- At a node the player owns, a traversal's counterfactual values: the others' reach times what each edge leads to, at
the node's infoset, plus its children's. -/
theorem
  counterfactual_traverse_mine
    {node  : I}
    (child : E → Tree I E P)
    (mine  : rules.player node = player)
  :
    ((Tree.move node child).traverse rules policy player reach).counterfactual info edge =
    sum (rules.menu node) (fun e => if node = info ∧ e = edge then reach * (child e).value rules policy player else 0) +
    sum (rules.menu node) fun e => ((child e).traverse rules policy player reach).counterfactual info edge
  :=
    by
    by_cases same : node = info
    · obtain rfl := same
      simp [
        Tree.traverse,
        Traversal.counterfactual,
        sum,
        tally_foldl,
        tally_gather,
        tally_nil,
        Function.comp_def,
        mine,
        traverse_value
      ]
    · simp [
        Tree.traverse,
        Traversal.counterfactual,
        sum,
        tally_foldl,
        tally_gather,
        tally_nil,
        Function.comp_def,
        mine,
        same
      ]

/-- At a node the player does not own, a traversal's counterfactual values are its children's, scaled by the
strategy. -/
theorem
  counterfactual_traverse_them
    {node     : I}
    (child    : E → Tree I E P)
    (distinct : rules.player node ≠ player)
  :
    ((Tree.move node child).traverse rules policy player reach).counterfactual info edge =
    sum (rules.menu node) fun e =>
      ((child e).traverse rules policy player (reach * policy node e)).counterfactual info edge
  :=
    by
    simp [
      Tree.traverse,
      Traversal.counterfactual,
      sum,
      tally_foldl,
      tally_nil,
      Function.comp_def,
      distinct
    ]

/-- Each player's traversal, picked from the traversals listed once per player, is that player's traversal. -/
theorem
  pick_traversals
    (rules   : Rules I E P)
    (tree    : Tree I E P)
    (policy  : Compute.Table I E)
    (players : List P)
    (player  : P)
  :
    pick rules tree policy (players.map fun player => (player, tree.traverse rules policy.get player 1)) player =
    tree.traverse rules policy.get player 1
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
