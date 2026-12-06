import Mccfr.Compute.Game
import Mccfr.Compute.Lawful
import Mccfr.Game.Value
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [Fintype E]
  [Nonempty E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- A rational tree's value, cast, is its game's value under the cast strategy. -/
theorem
  cast_value
    {rules    : Rules I E P}
    {past     : Past I}
    {policy   : I → E → Rat}
    {strategy : Strategy I}
    (lawful   : rules.Lawful past)
    (plays    : Casts policy fun info => (strategy info).density)
    (player   : P)
    (tree     : Tree I E P)
  :
    ((tree.value rules policy player : Rat) : ℝ) = tree.game.value strategy player
  :=
    by
    induction tree with
    | leaf reward =>
      rfl
    | roll odds child previous =>
      rw [
        Tree.value,
        Tree.game,
        Game.value,
        cast_sum lawful.edges
      ]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [
        Rat.cast_mul,
        previous e,
        cast_matching lawful.edges odds e
      ]
    | move info child previous =>
      rw [
        Tree.value,
        Tree.game,
        Game.value,
        cast_sum (lawful.menus info)
      ]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [
        Rat.cast_mul,
        previous a.1,
        plays info a
      ]

end Compute
