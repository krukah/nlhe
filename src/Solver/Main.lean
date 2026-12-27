import Solver.Check.Kuhn
import Solver.Check.Leduc

/-!
The solver held to account on Kuhn and Leduc. Prints what it finds and fails if any of it is off.
-/
open Solver Solver.Check

def
  main
  :
    IO UInt32
  :=
    report (kuhns ++ leducs)
