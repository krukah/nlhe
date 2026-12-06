import Mccfr.Compute.Gain
import Mccfr.Compute.Matching
import Mccfr.Compute.Reach
import Mccfr.Memory.Update
import Compute.Solve
namespace Compute

variable
  {I     : Type}
  {E     : Type}
  {P     : Type}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]
  [DecidableEq I]
  [DecidableEq E]
  {rules : Rules I E P}

/-- A rational memory, cast, is a real one: its regret and its weight at every legal edge. -/
structure
  Memory.Casts
    (memory : Compute.Memory I E)
    (real   : _root_.Memory I)
  :
    Prop
  where
    regret : Compute.Casts memory.regret.get real.regret
    weight : Compute.Casts memory.weight.get real.weight

/-- Rational regret matching at every infoset, cast, is regret matching on the cast table. -/
theorem
  casts_matching
    {past   : Past I}
    (lawful : rules.Lawful past)
    {table  : Compute.Table I E}
    {real   : _root_.Table I}
    (casts  : Casts table.get real)
  :
    Casts
      (rules.tabulate fun info => matching (rules.menu info) (table.get info)).get
      fun info => (Regret.current (real info)).density
  :=
    by
    intro info edge
    rw [
      get_tabulate rules _ (lawful.infos info) (mem_of_lists (lawful.menus info) edge),
      cast_matching (lawful.menus info) (table.get info) edge
    ]
    exact congrArg (fun regret => (Regret.current regret).density edge) (funext (casts info))

/-- A rational update, cast, is the update of the cast memory. -/
theorem
  casts_update
    {past   : Past I}
    (lawful : rules.Lawful past)
    {memory : Compute.Memory I E}
    {real   : _root_.Memory I}
    (casts  : memory.Casts real)
    {policy : Compute.Table I E}
    {values : Compute.Table I E}
    {flow   : _root_.Table I}
    (plays  : Casts policy.get fun info => (real.current info).density)
    (worth  : Casts values.get flow)
  :
    (memory.update rules policy values).Casts (real.update flow past)
  where
    regret := fun info edge => by
      simp only [Memory.update]
      rw [
        get_tabulate rules _ (lawful.infos info) (mem_of_lists (lawful.menus info) edge),
        Rat.cast_add,
        casts.regret info edge,
        cast_gain (lawful.menus info) (real.current info) _ _ (flow info) (plays info) (worth info) edge
      ]
      rfl
    weight := fun info edge => by
      simp only [Memory.update]
      rw [
        get_tabulate rules _ (lawful.infos info) (mem_of_lists (lawful.menus info) edge),
        Rat.cast_add,
        Rat.cast_mul,
        casts.weight info edge,
        lawful.past info,
        cast_reach plays (past info),
        plays info edge
      ]
      rfl

end Compute
