import Solver.Profile.Profile

namespace Solver

/-- How one encoding's information sets are known to another. An edge the other has no word for has no
counterpart, and what is there it reads as nothing learnt. -/
structure
  Lens
    {G     : Game}
    {H     : Game}
    (outer : Encoding G)
    (inner : Encoding H)
  where
    info : outer.Info → inner.Info
    edge : (at' : outer.Info) → Fin (outer.count at') → Option (Fin (inner.count (info at')))

/-- What `inner` knows, as `outer` asks it. -/
def
  Profile.through
    {G       : Game}
    {H       : Game}
    {outer   : Encoding G}
    {inner   : Encoding H}
    (profile : Profile inner)
    (lens    : Lens outer inner)
  :
    Profile outer
  :=
    fun info ↦
      let cell := profile (lens.info info)
      let read
          (row : Row (inner.count (lens.info info)))
        :
          Row (outer.count info)
        :=
          .ofFn fun i ↦ ((lens.edge info i).map (row[·])).getD 0
      {
        weight := read cell.weight
        regret := read cell.regret
        payoff := cell.payoff
        visits := cell.visits
      }

end Solver
