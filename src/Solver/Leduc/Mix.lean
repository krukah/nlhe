import Solver.Leduc.Edge

namespace Solver.Leduc

/-- How often each edge is taken. -/
abbrev
  Mix
  :=
    List (Edge × Float)

namespace Mix

def
  of
    (mix  : Mix)
    (edge : Edge)
  :
    Float
  :=
    (mix.lookup edge).getD 0

/-- The mean of several mixes. -/
def
  mean
    (mixes : Array Mix)
  :
    Mix
  :=
    [.fold, .check, .call, .raise].map fun edge ↦
      (edge, mixes.foldl (fun sum mix ↦ sum + of mix edge) 0 / mixes.size.toFloat)

end Mix
end Solver.Leduc
