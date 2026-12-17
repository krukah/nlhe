import Nlhe.Cfr.Keyspace

open Nlhe

/-- Prints the street-lookback row of the key table in `crates/nlhe/README.md`. -/
def
  main
  :
    IO Unit
  :=
    for r in [Regime.pluribus, .slumbot, .taper, .narrow] do
      IO.println s!"{repr r} {Keyspace.count r}"
