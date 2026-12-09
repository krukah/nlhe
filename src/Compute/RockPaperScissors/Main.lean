import Compute.RockPaperScissors
import Compute.Report

open Compute

/-- Rock-paper-scissors: rewards within one, worth `0`. Its only Nash
equilibrium is uniform play: `Example.RockPaperScissors.isNash_iff`. -/
def rockPaperScissors : Spec (Fin 2) (Fin 3) (Fin 2) where
  name  := "Rock-paper-scissors"
  rules := RockPaperScissors.rules
  tree  := RockPaperScissors.tree
  first := 0
  bound := 1
  worth := some (0)

def main (args : List String) : IO UInt32 :=
  rockPaperScissors.main args
