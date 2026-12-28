import Cast.Lawful
import Compute.Memory
import Mccfr.Memory
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [Info I E P]
  [DecidableEq E]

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

end Compute
