import Nlhe.Evaluation.Evaluator

namespace Nlhe

namespace Evaluator

def
  straightFlush
    (h : Hand)
  :
    Option Ranking
  :=
    do
      let suit ← flushSuit h
      let top ← run (h.of suit).ranks.toNat
      pure (.straightFlush top)

def
  fourOAK
    (h : Hand)
  :
    Option Ranking
  :=
    (oak h 4).map .fourOAK

def
  fullHouse
    (h : Hand)
  :
    Option Ranking
  :=
    do
      let trips ← oak h 3
      let pair ← oak h 2 (some trips)
      pure (.fullHouse trips pair)

def
  flush
    (h : Hand)
  :
    Option Ranking
  :=
    do
      let suit ← flushSuit h
      let high ← Rank.ofMask? (h.of suit).ranks.toNat
      pure (.flush high)

def
  straight
    (h : Hand)
  :
    Option Ranking
  :=
    (run h.ranks.toNat).map .straight

def
  threeOAK
    (h : Hand)
  :
    Option Ranking
  :=
    (oak h 3).map .threeOAK

/-- Two pair, or the one pair it degrades to. -/
def
  pairs
    (h : Hand)
  :
    Option Ranking
  :=
    (oak h 2).map fun high =>
      match oak h 2 (some high) with
      | some low => .twoPair high low
      | none => .onePair high

def
  highCard
    (h : Hand)
  :
    Option Ranking
  :=
    (oak h 1).map .highCard

/-- The best category in the hand. Only the empty hand has none. -/
def
  ranking?
    (h : Hand)
  :
    Option Ranking
  :=
    straightFlush h <|> fourOAK h <|> fullHouse h <|> flush h <|> straight h <|> threeOAK h <|> pairs h
      <|> highCard h


end Evaluator
end Nlhe
