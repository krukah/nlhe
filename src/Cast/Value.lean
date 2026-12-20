import Mccfr.Compute.Game
import Mccfr.Compute.Lawful
import Mccfr.Game.Value
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [Nonempty E]
  [Info I E P]

/-- A rational tree's value, cast, is its game's value under the cast strategy. -/
theorem
  cast_value
    {rules    : Rules I E P}
    {past     : InfosetPast I}
    {policy   : I → E → ℚ}
    {strategy : Strategy I}
    (lawful   : rules.Lawful past)
    (plays    : Casts policy fun info => (strategy info).density)
    (player   : P)
    (tree     : Tree I E P)
  :
    ((tree.value rules policy player : ℚ) : ℝ) = tree.game.value strategy player
  :=
    by
    induction tree with
    | leaf reward =>
      rfl
    | roll odds child previous =>
      simp [
        Tree.value,
        Tree.game,
        Game.value,
        cast_sum lawful.edges,
        previous,
        cast_matching lawful.edges odds
      ]
    | move info child previous =>
      simp [
        Tree.value,
        Tree.game,
        Game.value,
        cast_sum (lawful.menus info),
        previous,
        plays info
      ]

end Compute
