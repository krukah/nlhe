import Nlhe

open Nlhe

/-! The engine's `info/abstraction.rs` tests. -/

-- quantize inverts floatize on every river bucket, and floatize inverts quantize within a bucket
#guard (List.range (Abstraction.top + 1)).all fun q => Abstraction.quantize (Abstraction.floatize q) = q
#guard (List.range 101).all fun k =>
  let p : ℚ := k / 100
  |p - Abstraction.floatize (Abstraction.quantize p)| < 1 / Abstraction.top
-- every (street, index) round-trips, through the u16 too
#guard [Street.pref, .flop, .turn, .rive].all fun s => (List.finRange s.nAbstractions).all fun i =>
  let a := Abstraction.mk s i
  a.street == s && a.index == i.val && Abstraction.ofUInt16? a.toUInt16 == some a
#guard toString (Abstraction.mk .flop ⟨10, by decide⟩) = "F::0a"
#guard (Abstraction.ofEquity 1).index = 100 ∧ (Abstraction.ofEquity (1 / 2)).index = 50
