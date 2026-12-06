import Mccfr.Compute.Value
import Mccfr.Game.Counterfactual
namespace Compute

variable
  {I        : Type}
  {E        : Type}
  {P        : Type}
  [Fintype E]
  [Nonempty E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  {rules    : Rules I E P}
  {past     : Past I}
  {policy   : I → E → Rat}
  {strategy : Strategy I}
  {info     : I}

/-- Below `tree`, the rational counterfactual walk at `info`, cast, is its game's, whatever the others' reach. -/
def
  Tree.Walks
    (rules    : Rules I E P)
    (policy   : I → E → Rat)
    (strategy : Strategy I)
    (info     : I)
    (player   : P)
    (tree     : Tree I E P)
  :
    Prop
  :=
    ∀ (reach : Rat) (edge : Menu info),
    ((tree.counterfactual rules policy player info edge.1 reach : Rat) : ℝ) =
    tree.game.counterfactual strategy player (reach : ℝ) info edge

theorem
  walks_leaf
    {player : P}
    (reward : P → Rat)
  :
    (Tree.leaf reward).Walks rules policy strategy info player
  :=
    fun _ _ => Rat.cast_zero

theorem
  walks_roll
    {player   : P}
    (lawful   : rules.Lawful past)
    (odds     : E → Rat)
    (child    : E → Tree I E P)
    (previous : ∀ e, (child e).Walks rules policy strategy info player)
  :
    (Tree.roll odds child).Walks rules policy strategy info player
  :=
    by
    intro reach edge
    rw [
      Tree.counterfactual,
      Tree.game,
      Game.counterfactual_roll,
      cast_sum lawful.edges
    ]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [
      previous e,
      Rat.cast_mul,
      cast_matching lawful.edges odds e
    ]

theorem
  walks_self
    (lawful   : rules.Lawful past)
    (plays    : Casts policy fun info => (strategy info).density)
    (child    : E → Tree I E P)
    (previous : ∀ e, (child e).Walks rules policy strategy info (Info.player info))
  :
    (Tree.move info child).Walks rules policy strategy info (Info.player info)
  :=
    by
    intro reach edge
    rw [
      Tree.counterfactual,
      ite_eq_left (lawful.player info),
      ite_eq_left rfl,
      Tree.game,
      Game.counterfactual_self,
      Rat.cast_add,
      Rat.cast_mul,
      cast_value lawful plays,
      cast_sum (lawful.menus info)
    ]
    exact congrArg _ (Finset.sum_congr rfl fun a _ => previous a.1 reach edge)

theorem
  walks_mine
    (lawful   : rules.Lawful past)
    {node     : I}
    (child    : E → Tree I E P)
    (moved    : info ≠ node)
    (previous : ∀ e, (child e).Walks rules policy strategy info (Info.player node))
  :
    (Tree.move node child).Walks rules policy strategy info (Info.player node)
  :=
    by
    intro reach edge
    rw [
      Tree.counterfactual,
      ite_eq_left (lawful.player node),
      ite_eq_right moved,
      zero_add,
      Tree.game,
      Game.counterfactual_mine strategy (reach : ℝ) info edge _ moved,
      cast_sum (lawful.menus node)
    ]
    exact Finset.sum_congr rfl fun a _ => previous a.1 reach edge

theorem
  walks_them
    {player   : P}
    (lawful   : rules.Lawful past)
    (plays    : Casts policy fun info => (strategy info).density)
    {node     : I}
    (child    : E → Tree I E P)
    (distinct : Info.player node ≠ player)
    (previous : ∀ e, (child e).Walks rules policy strategy info player)
  :
    (Tree.move node child).Walks rules policy strategy info player
  :=
    by
    intro reach edge
    rw [
      Tree.counterfactual,
      ite_eq_right ((lawful.player node).trans_ne distinct),
      Tree.game,
      Game.counterfactual_them strategy (reach : ℝ) info edge _ distinct,
      cast_sum (lawful.menus node)
    ]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [
      previous a.1,
      Rat.cast_mul,
      plays node a
    ]

/-- The rational counterfactual walk, cast, is the game's. -/
theorem
  walks
    (lawful : rules.Lawful past)
    (plays  : Casts policy fun info => (strategy info).density)
    (info   : I)
    (player : P)
    (tree   : Tree I E P)
  :
    tree.Walks rules policy strategy info player
  :=
    by
    induction tree with
    | leaf reward =>
      exact walks_leaf reward
    | roll odds child previous =>
      exact walks_roll lawful odds child previous
    | move node child previous =>
      by_cases myturn : Info.player node = player
      · obtain rfl := myturn
        by_cases same : info = node
        · obtain rfl := same
          exact walks_self lawful plays child previous
        · exact walks_mine lawful child same previous
      · exact walks_them lawful plays child myturn previous

end Compute
