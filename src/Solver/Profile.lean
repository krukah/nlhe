import Solver.Game

/-!
What is known of a decision, and of all of them. A `Profile` is a function from information sets, so a
blueprint, a blueprint read through a coarser game, and a table still being trained are read the same way.
-/
namespace Solver

/-- What has been learnt at an information set with `k` edges. The payoff and the visits are the decision's,
not any one edge's. -/
structure
  Cell
    (k : Nat)
  where
    weight : Row k
    regret : Row k
    payoff : Float
    visits : Nat

namespace Cell

variable
  {k : Nat}

/-- The policy that regret matching plays next. -/
def
  current
    (cell : Cell k)
    (some : 0 < k)
  :
    Policy k
  :=
    .matching some cell.regret

/-- The policy that converges. -/
def
  average
    (cell : Cell k)
    (some : 0 < k)
  :
    Policy k
  :=
    .matching some cell.weight

/-- What each edge is worth: the decision's worth, and the edge's mean regret over it. -/
def
  values
    (cell : Cell k)
  :
    Row k
  :=
    cell.regret.map fun regret ↦ cell.payoff + regret / (max cell.visits 1).toFloat

end Cell

/-- A cell for every information set there is. Being a function, it is only as cheap to ask as whatever it
closes over: hold on to a solve's `Ledger`, not to the solve. -/
abbrev
  Profile
    {G    : Game}
    (code : Encoding G)
  :=
    (info : code.Info) → Cell (code.count info)

namespace Profile

variable
  {G    : Game}
  {code : Encoding G}

/-- Nothing learnt: only the regret each edge starts with. -/
def
  blank
    (code : Encoding G)
  :
    Profile code
  :=
    fun info ↦
      {
        weight := .replicate _ 0
        regret := .ofFn fun i ↦ code.prior (code.edge info i)
        payoff := 0
        visits := 0
      }

def
  average
    (profile : Profile code)
    (info    : code.Info)
  :
    Policy (code.count info)
  :=
    (profile info).average (code.menu info.1).some

def
  current
    (profile : Profile code)
    (info    : code.Info)
  :
    Policy (code.count info)
  :=
    (profile info).current (code.menu info.1).some

/-- How often `profile` takes an edge at an information set, or another that leads to the same state. -/
def
  odds
    (profile : Profile code)
    (info    : code.Info)
    (same    : G.Edge → Bool)
  :
    Float
  :=
    let policy := profile.average info
    Fin.foldl _ (fun sum i ↦ if same (code.edge info i) then sum + policy.mass[i] else sum) 0

/-- A finished blueprint to start another solve from: its average policy as weight, and no regret. -/
def
  freeze
    (profile : Profile code)
  :
    Profile code
  :=
    fun info ↦
      {
        weight := (profile.average info).mass
        regret := .replicate _ 0
        payoff := (profile info).payoff
        visits := 0
      }

end Profile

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
