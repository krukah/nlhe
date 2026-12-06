import Mccfr.Compute.Lists
namespace Compute

/-- Looking a key up among stored entries finds its entry. -/
theorem
  find_map
    {K      : Type}
    {V      : Type}
    [DecidableEq K]
    (none   : V)
    (entry  : K → V)
    {key    : K}
    {keys   : List K}
    (inside : key ∈ keys)
  :
    find none key (keys.map fun k => (k, entry k)) = entry key
  :=
    by
    induction keys with
    | nil =>
      exact absurd inside List.not_mem_nil
    | cons head rest previous =>
      rw [
        List.map_cons,
        find
      ]
      split_ifs with same
      · rw [same]
      · exact previous ((List.mem_cons.mp inside).resolve_left same)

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
      find_map [] (fun info => (rules.menu info).map fun edge => (edge, entry info edge)) known,
      find_map 0 (entry info) legal
    ]

end Compute
