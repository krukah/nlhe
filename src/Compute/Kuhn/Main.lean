import Compute.Kuhn
import Compute.Report

open Compute

/-- Kuhn poker: rewards within two chips (`Example.Kuhn.bounded`), two actions at each of its twelve infosets, worth
`-1/18` to the first player. `Example.Kuhn.isNash_average` proves the bound as `48 * √(2 * epochs) / epochs`; the
memory, average strategy and value are the library's, cast: `Compute.Kuhn.cast_solve`, `cast_average`, `cast_value`. -/
def kuhn : Spec Example.Kuhn.Spot Example.Kuhn.Edge (Fin 2) where
  name  := "Kuhn poker"
  rules := Kuhn.rules
  tree  := Kuhn.tree
  first := 0
  bound := 2
  arity := 2
  worth := -1 / 18

def main (args : List String) : IO UInt32 :=
  kuhn.main args
