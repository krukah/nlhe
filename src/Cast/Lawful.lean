import Mccfr.Compute.Lists
import Mccfr.Past
import Mccfr.Table
namespace Compute

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [Fintype E]
  [Fintype P]
  [DecidableEq P]
  [Info I E P]

/-- The lists a rational walk folds over are the library's: every infoset, every edge once, each menu once, the
same player and the same past at each infoset. -/
structure
  Rules.Lawful
    (rules : Rules I E P)
    (past  : Past I)
  :
    Prop
  where
    infos  : ∀ info, info ∈ rules.infos
    edges  : Lists rules.edges fun e => e
    menus  : ∀ info, Lists (rules.menu info) fun edge : Menu info => edge.1
    player : ∀ info, rules.player info = Info.player info
    past   : ∀ info, rules.past info = (past info).map fun choice => (choice.1, choice.2.1)

/-- A lawful table reads back what was stored in it, at every legal edge. -/
theorem
  Rules.Lawful.get_tabulate
    [DecidableEq I]
    [DecidableEq E]
    {rules  : Rules I E P}
    {past   : Past I}
    (lawful : rules.Lawful past)
    (entry  : I → E → Rat)
    (info   : I)
    (edge   : Menu info)
  :
    (rules.tabulate entry).get info edge.1 = entry info edge.1
  :=
    by
    rw [
      Table.get,
      Rules.tabulate,
      List.lookup_graph _ (lawful.infos info),
      Option.getD_some,
      List.lookup_graph _ (mem_of_lists (lawful.menus info) edge),
      Option.getD_some
    ]

/-- A rational table, cast, is a real one, at every legal edge. -/
def
  Casts
    (entry : I → E → Rat)
    (real  : _root_.Table I)
  :
    Prop
  :=
    ∀ info (edge : Menu info), (entry info edge.1 : ℝ) = real info edge

end Compute
