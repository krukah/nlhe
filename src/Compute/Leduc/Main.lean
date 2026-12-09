import Compute.Leduc
import Compute.Report

open Compute

/-- Leduc hold'em [Southey et al. 2005] as robopoker's `leduc` crate plays it, with one raise a round: rewards within
seven chips (`Example.Leduc.bounded`), 120 infosets. `Example.Leduc.isNash_average` proves the bound as
`1680 * √(2 * epochs) / epochs`; the memory, average strategy and value are the library's, cast:
`Compute.Leduc.cast_solve`, `cast_average`, `cast_value`. No closed form of the game's value is known; floating-point
CFR+ puts it near `-0.078` to player 0. The `-0.0856` often quoted is for the standard game, which allows a raise and
a re-raise each round. Exact CFR's numbers grow fast here: four epochs run in about seven seconds, eight in about
fourteen, with ε's numerator past 3900 digits. -/
def leduc : Spec Example.Leduc.Spot Example.Leduc.Edge (Fin 2) where
  name   := "Leduc hold'em"
  rules  := Leduc.rules
  tree   := Leduc.tree
  first  := 0
  bound  := 7
  worth  := none
  epochs := 4

def main (args : List String) : IO UInt32 :=
  leduc.main args
