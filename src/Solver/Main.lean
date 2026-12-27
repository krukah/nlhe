import Solver.Check
import Solver.Kuhn.Nash
import Solver.Leduc.Audit

/-!
The solver held to account on Kuhn and Leduc. Prints what it finds and fails if any of it is off.
-/
open Solver Solver.Check

def
  floored
  :
    Rule
  :=
    { regrets := .floored }

def
  kuhn
    (rule     : Rule)
    (sampling : Sampling)
  :
    Trainer Kuhn.code
  :=
    { root := fun _ _ ↦ .deal, rule, sampling }

def
  leduc
    (rule     : Rule)
    (sampling : Sampling)
  :
    Trainer Leduc.code
  :=
    { root := fun _ _ ↦ .deal, rule, sampling }

def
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

def
  weights
  :
    List (String × Weights)
  :=
    [("constant", .constant), ("linear", .linear), ("quadratic", .quadratic), ("exponential", .exponential)]

def
  samplings
  :
    List (String × Sampling)
  :=
    [
      ("external", .external),
      ("targeted", .targeted),
      ("prunable", .prunable),
      ("pluribus", .pluribus { warmup := 1024 })
    ]

/-- Every schedule under every way of sampling, on Kuhn. -/
def
  schedules
  :
    List (Unit → List Check)
  :=
    samplings.flatMap fun (sampling, scheme) ↦ regrets.flatMap fun (regret, regrets) ↦
      weights.map fun (weight, weights) _ ↦
        let profile := ((kuhn { regrets, weights } scheme).solve (2 ^ 15)).profile
        [under s!"kuhn {sampling} {regret} {weight}" 0.05 (profile.exploitability .deal)]

def
  equilibrium
  :
    Unit → List Check
  :=
    fun _ ↦
      let missed := Kuhn.misses ((kuhn floored .external).solve (2 ^ 18)).profile
      [{ name := "kuhn equilibrium", found := s!"{missed.length} of 12 missed", holds := missed.isEmpty }]

def
  blueprints
  :
    List (Unit → List Check)
  :=
    [
      ("floored", floored, Sampling.external, 0.12),
      ("floored, weighed by reach", { floored with realized := true }, .external, 0.12),
      ("discounted", { regrets := .discounted }, .external, 0.18),
      ("floored, pruned", floored, .prunable, 0.12)
    ].map fun (name, rule, sampling, limit) _ ↦
      [under s!"leduc {name}" limit (((leduc rule sampling).solve (2 ^ 18)).profile.exploitability .deal)]

/-- A batch of trees grown at once teaches what it would one tree at a time. -/
def
  batches
  :
    Unit → List Check
  :=
    fun _ ↦
      let ledger := ({ leduc floored .external with extra := 31 }).solve (2 ^ 18)
      let again := ({ leduc floored .external with extra := 31 }).solve (2 ^ 18)
      let gain := ledger.profile.exploitability .deal
      [
        under "leduc in batches" 0.3 gain,
        { name := "leduc again", found := "the same numbers", holds := gain == again.profile.exploitability .deal }
      ]

/-- The live stacks, each held to the worth of what the blueprint does. -/
def
  resolves
    (blueprint : Task (Ledger Leduc.code))
  :
    List (Unit → List Check)
  :=
    [[Leduc.Edge.raise], [.check, .raise], [.raise, .raise]].flatMap fun played ↦
      [((0 : Leduc.Card), "J"), (2, "Q"), (4, "K")].map fun (card, hand) _ ↦
        let audit := Leduc.Audit.after blueprint.get.profile played card
        let base := audit.loss audit.trained
        let trees := 2 ^ 13
        let name := s!"{" ".intercalate (played.map fun edge ↦ if edge = .raise then "raise" else "check")}, {hand}"
        let stacks :=
          [
            ("by bucket", audit.plain 0 trees),
            ("exact", audit.nested false (.byBucket _) trees),
            ("nested", audit.nested true (.byBucket _) trees),
            ("nested by hand", audit.nested true (.byHand _) trees)
          ]
        stacks.map fun (stack, solve) ↦
          under s!"leduc {name}, {stack}" 0.05 (audit.loss (Leduc.Audit.settled solve) - base)

/-- The hands that should fold fold, and a deal can be looked past. -/
def
  strengths
    (blueprint : Task (Ledger Leduc.code))
  :
    Unit → List Check
  :=
    fun _ ↦
      let audit := Leduc.Audit.after blueprint.get.profile [.raise]
      let live := fun card ↦ (Leduc.Audit.settled ((audit card).nested false (.byBucket _) (2 ^ 13)))
      let folds := fun card ↦ (live card).of .fold
      let far := (Leduc.Audit.settled ((audit 4).plain 1 (2 ^ 13))).of .fold
      [
        under "leduc a king folds" 0.02 (folds 4),
        under "leduc a queen folds less than a jack" 0 (folds 2 - folds 0),
        under "leduc a jack raises" 0.15 ((live 0).of .raise),
        under "leduc a king folds, looking past the deal" 0.05 far
      ]

def
  responses
  :
    Unit → List Check
  :=
    fun _ ↦
      let sharp := [0, 2 ^ 8, 2 ^ 12, 2 ^ 15].flatMap fun trees ↦
        let profile := ((leduc floored .external).solve trees).profile
        let gain := Leduc.localGain profile
        let most := profile.exploitability .deal
        [
          under s!"leduc local response, {trees} trees" (most + 1e-4) gain,
          under s!"leduc local response, {trees} trees, half the most" gain (most / 2)
        ]
      let trainer : Trainer Leduc.coarse := { root := fun _ _ ↦ .deal, rule := floored }
      let coarse := (trainer.solve (2 ^ 15)).profile
      let seen := coarse.through Leduc.blur
      let gain := Leduc.localGain seen
      sharp ++ [
        under "leduc local response to a coarse blueprint" (seen.exploitability .deal + 1e-4) gain,
        under "leduc what the buckets hide, twice" gain (2 * coarse.exploitability .deal)
      ]

def
  main
  :
    IO UInt32
  :=
    do
      let blueprint := Task.spawn fun _ ↦ (leduc floored .external).solve (2 ^ 18)
      let work :=
        schedules ++ [equilibrium, batches, strengths blueprint, responses] ++ blueprints ++ resolves blueprint
      report work
