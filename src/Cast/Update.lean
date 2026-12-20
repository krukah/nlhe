import Mccfr.Compute.InstantaneousRegret
import Mccfr.Compute.Matching
import Mccfr.Compute.Reach
import Mccfr.Memory.Update
import Compute.CfrVanilla
namespace Compute

variable
  {I     : Type}
  {E     : Type}
  {P     : Type}
  [Info I E P]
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
    {past   : InfosetPast I}
    (lawful : rules.Lawful past)
    {table  : Compute.Table I E}
    {real   : _root_.Table I}
    (casts  : Casts table.get real)
  :
    Casts
      (table.matching rules).get
      fun info => (Regret.matching (real info)).density
  :=
    by
    intro info edge
    rw [
      Table.matching,
      lawful.get_tabulate _ info edge,
      cast_matching (lawful.menus info) (table.get info) edge
    ]
    exact congrArg (fun regret => (Regret.matching regret).density edge) (funext (casts info))

/-- A rational update, cast, is the update of the cast memory. -/
theorem
  casts_update
    {past   : InfosetPast I}
    (lawful : rules.Lawful past)
    {memory : Compute.Memory I E}
    {real   : _root_.Memory I}
    (casts  : memory.Casts real)
    {policy : Compute.Table I E}
    {values : Compute.Table I E}
    {table  : _root_.Table I}
    (plays  : Casts policy.get fun info => (real.currentStrategy info).density)
    (worth  : Casts values.get table)
  :
    (memory.update rules policy values).Casts (real.update table past)
  where
    regret := fun info edge => by
      simp only [Memory.update]
      rw [
        lawful.get_tabulate _ info edge,
        Rat.cast_add,
        casts.regret info edge,
        cast_instantaneousRegret (lawful.menus info) (real.currentStrategy info) _ _ (table info) (plays info)
          (worth info) edge
      ]
      rfl
    weight := fun info edge => by
      simp only [Memory.update]
      rw [
        lawful.get_tabulate _ info edge,
        Rat.cast_add,
        Rat.cast_mul,
        casts.weight info edge,
        lawful.past info,
        cast_reach plays (past info),
        plays info edge
      ]
      rfl

end Compute
