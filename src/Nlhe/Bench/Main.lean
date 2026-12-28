import Nlhe

/-! Native benchmark of the hot card operations: `lake exe nlhe-bench`. Every loop folds its
results into a checksum that is printed, so nothing is optimized away. -/

open Nlhe

/-- A deterministic stream of seven-card hands (a 64-bit LCG; duplicates collapse). -/
def
  hands
    (n : Nat)
  :
    Array Hand
  :=
    Id.run do
      let mut out := Array.mkEmpty n
      let mut x : UInt64 := 0x9E3779B97F4A7C15
      for _ in [0:n] do
        let mut cards := []
        for _ in [0:7] do
          x := x * 6364136223846793005 + 1442695040888963407
          let i := ((x >>> 33) % 52).toNat
          cards := Card.ofIndex ⟨i % 52, Nat.mod_lt _ (by decide)⟩ :: cards
        out := out.push (Hand.ofList cards)
      return out

def
  time
    (label  : String)
    (reps   : Nat)
    (sample : Array Hand)
    (f      : Hand → Nat)
  :
    IO Unit
  :=
    do
      let start ← IO.monoNanosNow
      let mut sum := 0
      for _ in [0:reps] do
        for h in sample do
          sum := sum + f h
      let stop ← IO.monoNanosNow
      let per := (stop - start).toFloat / (reps * sample.size).toFloat
      IO.println s!"{label}: {per} ns/hand (checksum {sum})"

def
  main
  :
    IO Unit
  :=
    do
      let sample := hands 100000
      time "size" 100 sample Hand.size
      time "ranks" 100 sample fun h => h.ranks.toNat
      time "cards" 10 sample fun h => h.cards.length
      time "contains" 100 sample fun h => if h.contains (Card.ofIndex 17) then 1 else 0
      time "count" 10 sample fun h => h.count .seven
      time "oak" 10 sample fun h => ((Evaluator.oak h 2).map (·.toFin.val)).getD 13
      time "flushSuit" 10 sample fun h => ((Evaluator.flushSuit h).map (·.toFin.val)).getD 4
      time "run" 10 sample fun h => ((Evaluator.run h.ranks.toNat).map (·.toFin.val)).getD 13
      time "ofMask?" 10 sample fun h => ((Rank.ofMask? h.ranks.toNat).map (·.toFin.val)).getD 13
      time "ranking" 3 sample fun h => ((Evaluator.ranking? h).map (·.key)).getD 0
      time "highest" 3 sample fun h => Evaluator.highest h.ranks.toNat 4
      time "eligible" 3 sample fun h => Evaluator.eligible h (.highCard .two)
      time "kickers" 3 sample fun h => (Evaluator.kickers h (.highCard .two)).toNat
      time "strength" 3 sample fun h => ((Strength.of? h).map (·.key)).getD 0
      time "won" 1 (sample.extract 0 2000) fun h => match h.cards with
        | a :: b :: board => ((Observation.ofHands? (Hand.ofList [a, b]) (Hand.ofList board)).map (·.won)).getD 0
        | _ => 0
      time "projected" 1 (sample.extract 0 200) fun h => match h.cards with
        | a :: b :: _ :: board => ((Observation.ofHands? (Hand.ofList [a, b]) (Hand.ofList board)).map
            fun o => (o.projected * 1000000).floor.toNat).getD 0
        | _ => 0
