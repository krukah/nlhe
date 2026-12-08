import Mccfr.Compute.Lists
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [DecidableEq I]
  [DecidableEq E]

/-- A table reads back what was stored in it, at a listed infoset's legal edge. -/
theorem
  get_tabulate
    (rules : Rules I E P)
    (entry : I → E → Rat)
    {info  : I}
    {edge  : E}
    (known : info ∈ rules.infos)
    (legal : edge ∈ rules.menu info)
  :
    (rules.tabulate entry).get info edge = entry info edge
  :=
    by
    rw [
      Table.get,
      Rules.tabulate,
      List.lookup_graph _ known,
      Option.getD_some,
      List.lookup_graph _ legal,
      Option.getD_some
    ]

end Compute
