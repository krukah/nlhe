import Compute.Leduc
import Compute.Report

open Compute

/-- Leduc hold'em [Southey et al. 2005], at most two bets a round: rewards within thirteen chips
(`Example.Leduc.bounded`), 288 infosets, 96 with three actions and 192 with two. `Example.Leduc.isNash_averageStrategy` proves
the bound as `(4992 * √(2 * epochs) + 2496 * √(3 * epochs)) / epochs`; the memory, average strategy and value are the
library's, cast: `Compute.Leduc.cast_cfrVanilla`, `cast_averageStrategy`, `cast_value`. No exact value of the game is published:
[Waugh et al. 2015] puts it at about `-0.08` to player 0; the `-0.0856` often quoted has no source we could check, and
12000 epochs of floating-point CFR+ on an independent model give `-0.0851` at exploitability `0.040`. Exact CFR's
numbers grow fast here: the default six epochs run in about three seconds, with ε's numerator past 3000 digits; eight
take about seven seconds, past 22000. -/
def
  leduc
  :
    Spec Example.Leduc.Spot Example.Leduc.Edge (Fin 2)
  where
    name   := "Leduc hold'em"
    rules  := Leduc.rules
    tree   := Leduc.tree
    first  := 0
    bound  := 13
    worth  := none
    epochs := 6

def
  main
    (args : List String)
  :
    IO UInt32
  :=
    leduc.main args
