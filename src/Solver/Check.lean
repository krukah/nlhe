import Style

/-!
Things an executable finds out about the solver, and whether they hold.
-/
namespace Solver

/-- To three decimals. -/
def
  fixed
    (x : Float)
  :
    String
  :=
    let mills := (x.abs * 1000).round.toUInt64.toNat
    s!"{if x < 0 then "-" else ""}{mills / 1000}.{(toString (1000 + mills % 1000)).drop 1}"

/-- One thing that should hold, and what was found. -/
structure
  Check
  where
    name  : String
    found : String
    holds : Bool

namespace Check

/-- A number that should come in under a limit. -/
def
  under
    (name  : String)
    (limit : Float)
    (found : Float)
  :
    Check
  :=
    { name, found := s!"{fixed found} < {fixed limit}", holds := found < limit }

/-- Something that should be so in every case. -/
def
  every
    {α     : Type}
    [ToString α]
    (name  : String)
    (cases : List α)
    (holds : α → Bool)
  :
    Check
  :=
    match cases.find? (!holds ·) with
    | some case => { name, found := s!"not in {case}", holds := false }
    | none => { name, found := s!"{cases.length} cases", holds := !cases.isEmpty }

/-- Works the checks out side by side and prints them. Fails if any of them does. -/
def
  report
    (work : List (Unit → List Check))
  :
    IO UInt32
  :=
    do
      let checks := (work.map (Task.spawn ·)).flatMap Task.get
      for check in checks do
        IO.println s!"{if check.holds then "ok  " else "FAIL"} {check.name}: {check.found}"
      let failed := checks.filter (!·.holds)
      IO.println s!"{checks.length - failed.length} of {checks.length} hold"
      return if failed.isEmpty then 0 else 1

end Check
end Solver
