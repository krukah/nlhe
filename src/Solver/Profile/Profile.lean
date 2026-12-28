import Solver.Game.Encoding
import Solver.Profile.Cell

/-!
What is known of a decision, and of all of them. A `Profile` is a function from information sets, so a
blueprint, a blueprint read through a coarser game, and a table still being trained are read the same way.
-/
namespace Solver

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
end Solver
