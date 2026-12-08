import Compute.Kuhn

open Compute

local notation "ℚ" => Rat

/-- A rational to six decimal places, rounded toward zero. -/
def decimal (value : ℚ) : String :=
  let scaled := (value * 1000000).num.natAbs / (value * 1000000).den
  let whole  := toString (scaled / 1000000)
  let digits := toString (scaled % 1000000)
  let sign   := if value < 0 then "-" else ""
  sign ++ whole ++ "." ++ "".pushn '0' (6 - digits.length) ++ digits

/-- A rational in full, or with the middle of a long numerator and denominator left out. -/
def fraction (value : ℚ) (exact : Bool) : String :=
  let short := fun (digits : String) =>
    if exact || digits.length ≤ 60
    then digits
    else (digits.take 12).toString ++ "…" ++ (digits.takeEnd 12).toString ++ s!" ({digits.length} digits)"
  short (toString value.num) ++ " / " ++ short (toString value.den)

/-- Kuhn poker's rewards lie within two chips of zero: `Example.Kuhn.bounded`. -/
def bound : Nat := 2

/-- Every one of Kuhn poker's infosets has two actions. -/
def arity : Nat := 2

/-- The bound of `Extensive.isNash_average` is `(Σ player, Σ info of player, 2 * bound * √(arity * epochs)) / epochs`,
which here is `scale * √(arity * epochs) / epochs`, with one `2 * bound` for each of the twelve infosets:
`Example.Kuhn.isNash_average` proves it as `48 * √(2 * epochs) / epochs`. -/
def scale : Nat := 2 * bound * Kuhn.rules.infos.length

/-- Whether `exploit ≤ scale * √(arity * epochs) / epochs`, decided in exact arithmetic: both sides of
`exploit * epochs ≤ scale * √(arity * epochs)` are squared, unless the left is negative. -/
def within (exploit : ℚ) (epochs : Nat) : Bool :=
  exploit ≤ 0 || (exploit * epochs) * (exploit * epochs) ≤ (scale * scale * (arity * epochs) : Nat)

/-- The bound to six decimal places, from an integer square root. -/
def limit (epochs : Nat) : ℚ :=
  (scale * Nat.sqrt (arity * epochs * 1000000000000) : Nat) / (1000000 * epochs : Nat)

/-- Run vanilla CFR on Kuhn poker for `epochs` epochs and report on its average strategy. The memory, the average
strategy and its value are the library's, cast: `Compute.Kuhn.cast_solve`, `cast_average` and `cast_value`. The
exploitability is the best pure deviation's gain, which no theorem yet ties to `Extensive.exploit`. -/
def report (epochs : Nat) (exact : Bool) : IO Bool := do
  let memory  := solve Kuhn.rules Kuhn.tree epochs
  let average := memory.average Kuhn.rules
  let exploit := exploit Kuhn.rules Kuhn.tree average.get
  let value   := Kuhn.tree.value Kuhn.rules average.get 0
  let holds   := within exploit epochs
  IO.println s!"epochs         T = {epochs}"
  IO.println s!"exploitability ε = {decimal exploit} = {fraction exploit exact}"
  IO.println s!"bound            = {decimal (limit epochs)}   ({scale} √({arity} T) / T)"
  IO.println s!"value to player 0 = {decimal value} = {fraction value exact}"
  IO.println s!"                    (Kuhn poker is worth -1/18 = {decimal (-1 / 18)})"
  IO.println s!"(ε T)² ≤ {scale}² · {arity} T : {holds}"
  return holds

/-- `lake exe kuhn [epochs] [exact]`: exit code 0 when the exploitability after every reported number of epochs is
within the proved bound. Exact vanilla CFR roughly doubles the digits of its regrets every few epochs (some ten
thousand digits by epoch 32, a million by epoch 40), so the default stops at 32. -/
def main (args : List String) : IO UInt32 := do
  let epochs := (args.head?.bind String.toNat?).getD 32
  let exact  := args.contains "exact"
  let mut holds := true
  for t in [1, 2, 4, 8, 16] do
    if t < epochs then
      holds := (← report t exact) && holds
      IO.println ""
  holds := (← report epochs exact) && holds
  return if holds then 0 else 1
