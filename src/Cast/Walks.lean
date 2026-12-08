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
abbrev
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
    Tree.rec
      (fun _ _ _ => Rat.cast_zero)
      (fun _ _ previous _ _ => by
        simp [
          Tree.counterfactual,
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
            simp [
              Tree.counterfactual,
              lawful.player,
              Tree.game,
              Game.counterfactual_self,
              cast_sum (lawful.menus _),
              previous,
              cast_value lawful plays
            ]
          · simp [
              Tree.counterfactual,
              lawful.player,
              same,
              Tree.game,
              Game.counterfactual_mine,
              cast_sum (lawful.menus _),
              previous
            ]
        · simp [
            Tree.counterfactual,
            lawful.player,
            myturn,
            Tree.game,
            Game.counterfactual_them,
            cast_sum (lawful.menus _),
            previous,
            plays node
          ])
      tree

end Compute
