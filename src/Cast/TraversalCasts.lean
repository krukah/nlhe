import Mccfr.Compute.Value
import Mccfr.Compute.Traverse
import Mccfr.Game.Counterfactual
namespace Compute

variable
  {I        : Type}
  {E        : Type}
  {P        : Type}
  [Nonempty E]
  [Info I E P]
  [DecidableEq E]
  {rules    : Rules I E P}
  {past     : InfosetPast I}
  {policy   : I → E → ℚ}
  {strategy : Strategy I}
  {info     : I}

/-- Below `tree`, the rational traversal's counterfactual values at `info`, cast, are its game's, whatever the others'
reach. -/
abbrev
  Tree.TraversalCasts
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
    (((tree.traverse rules policy player reach).counterfactual info edge.1 : ℚ) : ℝ) =
    tree.game.counterfactual strategy player (reach : ℝ) info edge

/-- The rational traversal's counterfactual values, cast, are the game's. -/
theorem
  traversalCasts
    (lawful : rules.Lawful past)
    (plays  : Casts policy fun info => (strategy info).density)
    (info   : I)
    (player : P)
    (tree   : Tree I E P)
  :
    tree.TraversalCasts rules policy strategy info player
  :=
    Tree.rec
      (fun _ _ _ => Rat.cast_zero)
      (fun _ _ previous _ _ => by
        simp [
          counterfactual_traverse_roll,
          Tree.game,
          Game.gather_roll,
          cast_sum lawful.edges,
          previous,
          cast_matching lawful.edges
        ])
      (fun node _ previous _ _ => by
        by_cases infosetsOf : Info.player node = player
        · obtain rfl := infosetsOf
          by_cases same : info = node
          · obtain rfl := same
            rw [counterfactual_traverse_mine _ (lawful.player info)]
            simp [
              Tree.game,
              Game.gather_self,
              cast_sum (lawful.menus _),
              previous,
              apply_ite,
              Finset.sum_ite_eq',
              cast_value lawful plays
            ]
          · simp [
              counterfactual_traverse_mine _ (lawful.player _),
              Ne.symm same,
              Tree.game,
              Game.gather_mine same,
              cast_sum (lawful.menus _),
              previous
            ]
        · simp [
            counterfactual_traverse_them _ ((lawful.player node).trans_ne infosetsOf),
            Tree.game,
            Game.gather_them infosetsOf,
            cast_sum (lawful.menus _),
            previous,
            plays node
          ])
      tree

end Compute
