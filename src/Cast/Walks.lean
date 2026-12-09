import Mccfr.Compute.Value
import Mccfr.Compute.Walk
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
  [DecidableEq E]
  {rules    : Rules I E P}
  {past     : Past I}
  {policy   : I → E → ℚ}
  {strategy : Strategy I}
  {info     : I}

/-- Below `tree`, the rational walk's counterfactual values at `info`, cast, are its game's, whatever the others'
reach. -/
abbrev
  Tree.Walks
    (rules    : Rules I E P)
    (policy   : I → E → ℚ)
    (strategy : Strategy I)
    (info     : I)
    (player   : P)
    (tree     : Tree I E P)
  :
    Prop
  :=
    ∀ (reach : ℚ) (edge : Menu info),
    (((tree.walk rules policy player reach).counterfactual info edge.1 : ℚ) : ℝ) =
    tree.game.counterfactual strategy player (reach : ℝ) info edge

/-- The rational walk's counterfactual values, cast, are the game's. -/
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
    Tree.rec
      (fun _ _ _ => Rat.cast_zero)
      (fun _ _ previous _ _ => by
        simp [
          counterfactual_walk_roll,
          Tree.game,
          Game.counterfactual_roll,
          cast_sum lawful.edges,
          previous,
          cast_matching lawful.edges
        ])
      (fun node _ previous _ _ => by
        by_cases myturn : Info.player node = player
        · obtain rfl := myturn
          by_cases same : info = node
          · obtain rfl := same
            rw [counterfactual_walk_mine _ (lawful.player info)]
            simp [
              Tree.game,
              Game.counterfactual_self,
              cast_sum (lawful.menus _),
              previous,
              apply_ite,
              Finset.sum_ite_eq',
              cast_value lawful plays
            ]
          · simp [
              counterfactual_walk_mine _ (lawful.player _),
              Ne.symm same,
              Tree.game,
              Game.counterfactual_mine _ _ _ _ _ same,
              cast_sum (lawful.menus _),
              previous
            ]
        · simp [
            counterfactual_walk_them _ ((lawful.player node).trans_ne myturn),
            Tree.game,
            Game.counterfactual_them _ _ _ _ _ myturn,
            cast_sum (lawful.menus _),
            previous,
            plays node
          ])
      tree

end Compute
