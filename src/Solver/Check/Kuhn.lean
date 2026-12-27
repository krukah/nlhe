import Solver.Check
import Solver.Kuhn.Nash
import Solver.Train.Trainer
import Solver.Tree.Exploit

/-!
Every schedule and every way of sampling, on Kuhn, whose equilibrium is known.
-/
namespace Solver.Check

private def
  kuhn
    (rule     : Rule)
    (sampling : Sampling)
  :
    Trainer Kuhn.code
  :=
    { root := fun _ _ ↦ .deal, rule, sampling }

private def
  regrets
  :
    List (String × Regrets)
  :=
    [
      ("summed", .summed),
      ("linear", .linear),
      ("discounted", .discounted),
      ("floored", .floored),
      ("asymmetric", .asymmetric)
    ]

private def
  weights
  :
    List (String × Weights)
  :=
    [("constant", .constant), ("linear", .linear), ("quadratic", .quadratic), ("exponential", .exponential)]

/-- The ways of sampling, and how many trees each is given: whole ones teach more, and take longer. -/
private def
  samplings
  :
    List (String × Sampling × Nat)
  :=
    [
      ("vanilla", .vanilla, 2 ^ 11),
      ("external", .external, 2 ^ 15),
      ("targeted", .targeted, 2 ^ 15),
      ("prunable", .prunable, 2 ^ 15),
      ("pluribus", .pluribus { warmup := 1024 }, 2 ^ 15)
    ]

/-- Every schedule under every way of sampling, on Kuhn. -/
private def
  schedules
  :
    List (Unit → List Check)
  :=
    samplings.flatMap fun (sampling, scheme, trees) ↦ regrets.flatMap fun (regret, regrets) ↦
      weights.map fun (weight, weights) _ ↦
        let profile := ((kuhn { regrets, weights } scheme).solve trees).profile
        [under s!"kuhn {sampling} {regret} {weight}" 0.05 (profile.exploitability .deal)]

private def
  equilibrium
  :
    Unit → List Check
  :=
    fun _ ↦
      let missed := Kuhn.misses ((kuhn { regrets := .floored } .external).solve (2 ^ 18)).profile
      [{ name := "kuhn equilibrium", found := s!"{missed.length} of 12 missed", holds := missed.isEmpty }]

/-- Everything Kuhn is asked. -/
def
  kuhns
  :
    List (Unit → List Check)
  :=
    equilibrium :: schedules

end Solver.Check
