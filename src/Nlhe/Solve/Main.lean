import Nlhe.Solve.Check.Blueprint
import Nlhe.Solve.Check.Live
import Nlhe.Solve.Check.Nesting
import Nlhe.Solve.Check.Respond
import Nlhe.Solve.Check.Train
import Nlhe.Solve.Runout.Buckets

/-!
The live solves held to account on one board. Prints what it finds and fails if any of it is off.
-/
open Nlhe Nlhe.Solve

def
  main
  :
    IO UInt32
  :=
    do
      let table := Runout.table ()
      let code := Runout.code table
      let hurried ← hurries code
      IO.println s!"{table.size} hands bucketed"
      Solver.Check.report [
        fun _ ↦ hurried,
        starts,
        drifts,
        trained code,
        rollouts code,
        strength code 7,
        strength code 10,
        settles code,
        remembers code,
        answers code,
        blocks code,
        adds code,
        robs code,
        trains code
      ]
