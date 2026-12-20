import Mccfr.Compute.Update
import Mccfr.Compute.TraversalCasts
import Mccfr.Extensive.CfrVanilla
namespace Compute

variable
  {I         : Type}
  {E         : Type}
  {P         : Type}
  [Nonempty E]
  [Info I E P]
  [DecidableEq E]
  {rules     : Rules I E P}
  {tree      : Tree I E P}
  {extensive : Extensive I}

/-- The rational values CFR feeds each infoset, cast, are the game's. -/
theorem
  casts_counterfactualTable
    {past     : InfosetPast I}
    (lawful   : rules.Lawful past)
    (tree     : Tree I E P)
    {policy   : Compute.Table I E}
    {strategy : Strategy I}
    (plays    : Casts policy.get fun info => (strategy info).density)
  :
    Casts
      (counterfactualTable rules tree policy).get
      fun info => tree.game.counterfactual strategy (Info.player info) 1 info
  :=
    by
    intro info edge
    rw [
      counterfactualTable,
      lawful.get_tabulate _ info edge,
      pick_traversals,
      lawful.player info,
      traversalCasts lawful plays info (Info.player info) tree 1 edge,
      Rat.cast_one
    ]

/-- One rational epoch, cast, is one epoch of the cast memory. -/
theorem
  casts_cfrVanillaStep
    (lawful : rules.Lawful extensive.past)
    (same   : tree.game = extensive.game)
    {memory : Compute.Memory I E}
    {real   : _root_.Memory I}
    (casts  : memory.Casts real)
  :
    (cfrVanillaStep rules tree memory).Casts (extensive.cfrVanillaStep real)
  :=
    by
    have plays := casts_matching lawful casts.regret
    have worth := casts_counterfactualTable lawful tree plays
    rw [same] at worth
    exact casts_update lawful casts plays worth

/-- The rational iterate, cast, is the library's: exact vanilla CFR [Zinkevich et al. 2007] over the rationals
computes `Extensive.cfrVanilla`, on any game whose rational rules are lawful and whose rational tree stands for it. -/
theorem
  casts_cfrVanilla
    (lawful : rules.Lawful extensive.past)
    (same   : tree.game = extensive.game)
    (epochs : ℕ)
  :
    (cfrVanilla rules tree epochs).Casts (extensive.cfrVanilla epochs)
  :=
    Nat.rec ⟨fun _ _ => Rat.cast_zero, fun _ _ => Rat.cast_zero⟩ (fun _ => casts_cfrVanillaStep lawful same) epochs

/-- The rational average strategy, cast, is the library's average strategy. -/
theorem
  casts_averageStrategy_cfrVanilla
    (lawful : rules.Lawful extensive.past)
    (same   : tree.game = extensive.game)
    (epochs : ℕ)
  :
    Casts
      ((cfrVanilla rules tree epochs).averageStrategy rules).get
      fun info => ((extensive.cfrVanilla epochs).averageStrategy info).density
  :=
    casts_matching lawful (casts_cfrVanilla lawful same epochs).weight

/-- The rational value of the rational average strategy, cast, is the game's value under the library's. -/
theorem
  cast_value_averageStrategy
    (lawful : rules.Lawful extensive.past)
    (same   : tree.game = extensive.game)
    (epochs : ℕ)
    (player : P)
  :
    ((tree.value rules ((cfrVanilla rules tree epochs).averageStrategy rules).get player : ℚ) : ℝ) =
    extensive.game.value (extensive.cfrVanilla epochs).averageStrategy player
  :=
    by
    rw [← same]
    exact cast_value lawful (casts_averageStrategy_cfrVanilla lawful same epochs) player tree

end Compute
