import Nlhe

/-! Native benchmark of the hot card operations: `lake exe nlhe-bench`. Every loop folds its
results into a checksum that is printed, so nothing is optimized away. -/

open Nlhe

/-- A deterministic stream of seven-card hands (a 64-bit LCG; duplicates collapse). -/
def hands (n : Nat) : Array Hand := Id.run do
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

def time (label : String) (reps : Nat) (hs : Array Hand) (f : Hand → Nat) : IO Unit := do
  let start ← IO.monoNanosNow
  let mut sum := 0
  for _ in [0:reps] do
    for h in hs do
      sum := sum + f h
  let stop ← IO.monoNanosNow
  let per := (stop - start).toFloat / (reps * hs.size).toFloat
  IO.println s!"{label}: {per} ns/hand (checksum {sum})"

def main : IO Unit := do
  let hs := hands 100000
  time "size" 100 hs Hand.size
  time "ranks" 100 hs fun h => h.ranks.toNat
  time "cards" 10 hs fun h => h.cards.length
  time "contains" 100 hs fun h => if h.contains (Card.ofIndex 17) then 1 else 0
  time "strength" 3 hs fun h => (Strength.of h).key
