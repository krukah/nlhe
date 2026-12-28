import Solver.Profile.Profile

namespace Solver

/-- What rivals are drawn in proportion to, at an information set. -/
abbrev
  Guide
    {G    : Game}
    (code : Encoding G)
  :=
    (info : code.Info) → Cell (code.count info) → Row (code.count info)

namespace Guide

variable
  {G    : Game}
  (code : Encoding G)

/-- What they play on average. -/
def
  average
  :
    Guide code
  :=
    fun _ cell ↦ cell.weight.floor Row.tiny

/-- What they play now, except that an edge really played at a public state is drawn at least as often as all
the others there together: the solve is for what comes after it. -/
def
  following
    (played : Array (code.Public × G.Edge))
  :
    Guide code
  :=
    fun info cell ↦
      let mass := cell.regret.floor Row.tiny
      let whole := mass.total
      .ofFn fun i ↦
        if played.any fun (at', edge) ↦ at' = info.1 && edge = code.edge info i then
          max mass[i] (whole - mass[i])
        else
          mass[i]

end Guide
end Solver
