import Nlhe

open Nlhe

def
  aceHigh
  :
    Strength
  :=
    .mk (.highCard .ace) .empty
def
  onePair
  :
    Strength
  :=
    .mk (.onePair .ace) .empty
def
  twoPair
  :
    Strength
  :=
    .mk (.twoPair .ace .king) .empty
def
  triplets
  :
    Strength
  :=
    .mk (.threeOAK .ace) .empty
def
  theNuts
  :
    Strength
  :=
    .mk (.straight .ace) .empty

def
  rewards
    (ledger : List (Chips × State × Strength))
  :
    List Chips
  :=
    (Showdown.settle (ledger.map fun (risked, status, strength) => Settlement.ante risked status strength)).map
      (·.pnl.reward)

#guard rewards [(100, .betting, aceHigh), (100, .betting, onePair)] = [0, 200]
#guard rewards [(50, .folding, theNuts), (100, .betting, twoPair), (75, .folding, theNuts), (100, .betting, onePair)]
  = [0, 325, 0, 0]
#guard rewards [(100, .betting, twoPair), (100, .betting, twoPair), (100, .betting, onePair)] = [150, 150, 0]
#guard rewards
    [
      (200, .betting, theNuts),
      (150, .shoving, triplets),
      (200, .betting, twoPair),
      (100, .shoving, onePair),
      (50, .folding, theNuts)
    ]
  = [700, 0, 0, 0, 0]
#guard rewards [(150, .shoving, theNuts), (200, .shoving, triplets), (350, .shoving, onePair), (50, .shoving, aceHigh)]
  = [500, 100, 150, 0]
#guard rewards [(50, .shoving, theNuts), (100, .shoving, triplets), (150, .betting, onePair), (150, .betting, aceHigh)]
  = [200, 150, 100, 0]
#guard rewards [(50, .shoving, twoPair), (100, .betting, onePair), (100, .betting, aceHigh)] = [150, 100, 0]
#guard rewards [(50, .shoving, theNuts), (100, .betting, twoPair), (100, .betting, twoPair)] = [150, 50, 50]
#guard rewards [(50, .folding, theNuts), (100, .betting, aceHigh), (75, .folding, theNuts), (25, .folding, theNuts)]
  = [0, 250, 0, 0]

-- dead money: a folded seat that put in more than every live seat leaves chips unclaimed, which
-- is why `Showdown.run_sum` asks for `Covered`
#guard rewards [(100, .folding, theNuts), (50, .betting, aceHigh)] = [0, 100]

example
  (ledger  : List Settlement)
  (covered : Showdown.Covered ledger)
  :
    (Showdown.run ledger).rewards.sum = Showdown.risked ledger
  :=
    Showdown.run_sum covered
