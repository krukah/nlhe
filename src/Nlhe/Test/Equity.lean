import Nlhe
import Nlhe.Cards.Observation.Parse

open Nlhe

/-! River equity counts every opposing pocket; before the river it is the mean over runouts. -/

def
  view
    (s : String)
  :
    Observation
  :=
    (Observation.parse? s).get!

#guard (view "AsKs~QsJsTs2d3c").pockets = 990
#guard (view "AsKs~QsJsTs2d3c").equity = 1
#guard (view "2c3d~AsKsQsJsTs").equity = 1 / 2
#guard (view "2c7d~AsAhKsKh9c").equity < 1 / 2
#guard (view "AsKs~QsJsTs2d").projected = 1
#guard (view "2c7d~AsAhKsKh9c").projected = (view "2c7d~AsAhKsKh9c").equity
#guard (view "2c7d~AsAhKsKh").projected < 1 / 2
