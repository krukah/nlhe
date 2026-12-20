import Compute.RockPaperScissors
import Compute.Report

open Compute

/-- Rock-paper-scissors: rewards within one, worth `0`. Its only Nash equilibrium is uniform play
(`Example.RockPaperScissors.isNash_iff`), which CFR plays from its first epoch. -/
def
  rockPaperScissors
  :
    Spec (Normal.Turn (Fin 3) (Fin 3)) (Fin 3 ⊕ Fin 3) (Normal.Turn (Fin 3) (Fin 3))
  where
    name  := "Rock-paper-scissors"
    rules := RockPaperScissors.rules
    tree  := RockPaperScissors.tree RockPaperScissors.beats
    first := Normal.Turn.row
    bound := 1
    worth := some 0

/-- Weighted rock-paper-scissors: a win involving scissors pays two, so rewards lie within two; worth `0`. Its only
Nash equilibrium is rock and paper two times in five each, scissors one time in five
(`Example.RockPaperScissors.Weighted.isNash_iff`). The memory, average strategy and value are the library's, cast:
`Compute.RockPaperScissors.cast_cfrVanilla`, `cast_averageStrategy`, `cast_value`. -/
def
  weightedRockPaperScissors
  :
    Spec (Normal.Turn (Fin 3) (Fin 3)) (Fin 3 ⊕ Fin 3) (Normal.Turn (Fin 3) (Fin 3))
  where
    name  := "Weighted rock-paper-scissors"
    rules := RockPaperScissors.rules
    tree  := RockPaperScissors.tree RockPaperScissors.weighted
    first := Normal.Turn.row
    bound := 2
    worth := some 0

/-- `lake exe rps [epochs] [exact] [symmetric]`: weighted rock-paper-scissors, or with `symmetric` the plain game. -/
def
  main
    (args : List String)
  :
    IO UInt32
  :=
    if args.contains "symmetric"
    then rockPaperScissors.main (args.erase "symmetric")
    else weightedRockPaperScissors.main args
