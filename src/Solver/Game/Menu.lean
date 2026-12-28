import Style

namespace Solver

/-- The edges open at a decision. There is always one. -/
structure
  Menu
    (Edge : Type)
  where
    edges : Array Edge
    some  : 0 < edges.size

namespace Menu

variable
  {Edge : Type}

abbrev
  count
    (menu : Menu Edge)
  :
    Nat
  :=
    menu.edges.size

abbrev
  edge
    (menu : Menu Edge)
    (i    : Fin menu.count)
  :
    Edge
  :=
    menu.edges[i]

/-- Where an edge is on the menu, if it is there. -/
def
  find?
    [DecidableEq Edge]
    (menu : Menu Edge)
    (edge : Edge)
  :
    Option (Fin menu.count)
  :=
    menu.edges.finIdxOf? edge

/-- `edges`, or `other` alone if there are none. -/
def
  ofArray
    (edges : Array Edge)
    (other : Edge)
  :
    Menu Edge
  :=
    if some : 0 < edges.size then
      ⟨edges, some⟩
    else
      ⟨#[other], by simp⟩

/-- The same menu, its edges written another way. -/
def
  map
    {Other : Type}
    (menu  : Menu Edge)
    (write : Edge → Other)
  :
    Menu Other
  :=
    ⟨menu.edges.map write, by simpa using menu.some⟩

end Menu
end Solver
