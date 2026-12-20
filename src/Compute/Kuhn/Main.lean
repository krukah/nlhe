import Compute.Kuhn
import Compute.Report

open Compute

/-- Kuhn poker: rewards within two chips (`Example.Kuhn.bounded`), worth `-1/18` to the first player.
`Example.Kuhn.isNash_averageStrategy` proves the bound as `48 * √(2 * epochs) / epochs`; the memory, average strategy and
value are the library's, cast: `Compute.Kuhn.cast_cfrVanilla`, `cast_averageStrategy`, `cast_value`. -/
def
  kuhn
  :
    Spec Example.Kuhn.Spot Example.Kuhn.Edge (Fin 2)
  where
    name  := "Kuhn poker"
    rules := Kuhn.rules
    tree  := Kuhn.tree
    first := 0
    bound := 2
    worth := some (-1 / 18)

def
  main
    (args : List String)
  :
    IO UInt32
  :=
    kuhn.main args
