import Mccfr.Compute.Update
import Mccfr.Compute.Walks
import Mccfr.Extensive.Solve
import Compute.Solve
namespace Compute

variable
  {I         : Type}
  {E         : Type}
  {P         : Type}
  [Fintype E]
  [Nonempty E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]
  {rules     : Rules I E P}
  {tree      : Tree I E P}
  {extensive : Extensive I}

/-- The rational values CFR feeds each infoset, cast, are the game's. -/
theorem
  casts_flow
    {past     : Past I}
    (lawful   : rules.Lawful past)
    (tree     : Tree I E P)
    {policy   : Compute.Table I E}
    {strategy : Strategy I}
    (plays    : Casts policy.get fun info => (strategy info).density)
  :
    Casts
      (flow rules tree policy).get
      fun info => tree.game.counterfactual strategy (Info.player info) 1 info
  :=
    by
    intro info edge
    rw [
      flow,
      get_tabulate rules _ (lawful.infos info) (mem_of_lists (lawful.menus info) edge),
      lawful.player info,
      walks lawful plays info (Info.player info) tree 1 edge,
      Rat.cast_one
    ]

/-- One rational epoch, cast, is one epoch of the cast memory. -/
theorem
  casts_step
    (lawful : rules.Lawful extensive.past)
    (same   : tree.game = extensive.game)
    {memory : Compute.Memory I E}
    {real   : _root_.Memory I}
    (casts  : memory.Casts real)
  :
    (step rules tree memory).Casts (extensive.step real)
  :=
    by
    have plays := casts_matching lawful casts.regret
    have worth := casts_flow lawful tree plays
    rw [same] at worth
    exact casts_update lawful casts plays worth

/-- The rational iterate, cast, is the library's: exact vanilla CFR over the rationals computes `Extensive.solve`. -/
theorem
  casts_solve
    (lawful : rules.Lawful extensive.past)
    (same   : tree.game = extensive.game)
    (epochs : ℕ)
  :
    (solve rules tree epochs).Casts (extensive.solve epochs)
  :=
    by
    induction epochs with
    | zero =>
      exact ⟨fun _ _ => Rat.cast_zero, fun _ _ => Rat.cast_zero⟩
    | succ t previous =>
      exact casts_step lawful same previous

/-- The rational average strategy, cast, is the library's average strategy. -/
theorem
  casts_average_solve
    (lawful : rules.Lawful extensive.past)
    (same   : tree.game = extensive.game)
    (epochs : ℕ)
  :
    Casts
      ((solve rules tree epochs).average rules).get
      fun info => ((extensive.solve epochs).average info).density
  :=
    casts_matching lawful (casts_solve lawful same epochs).weight

/-- The rational value of the rational average strategy, cast, is the game's value under the library's. -/
theorem
  cast_value_average
    (lawful : rules.Lawful extensive.past)
    (same   : tree.game = extensive.game)
    (epochs : ℕ)
    (player : P)
  :
    ((tree.value rules ((solve rules tree epochs).average rules).get player : Rat) : ℝ) =
    extensive.game.value (extensive.solve epochs).average player
  :=
    by
    rw [← same]
    exact cast_value lawful (casts_average_solve lawful same epochs) player tree

end Compute
