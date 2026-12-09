import Compute.Exploit
namespace Compute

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

/-- A game to run CFR on: its rules and tree, and what the report compares against. -/
structure Spec (I E P : Type) where
  /-- The game's name, for the report. -/
  name   : String
  rules  : Rules I E P
  tree   : Tree I E P
  /-- The player whose value is reported. -/
  first  : P
  /-- Every reward lies within `bound` of zero. -/
  bound  : Nat
  /-- Every infoset has `arity` actions. -/
  arity  : Nat
  /-- The game's value to `first`, known in closed form. -/
  worth  : ℚ

variable {I E P : Type} [DecidableEq I] [DecidableEq E] [DecidableEq P]

/-- The bound of `Extensive.isNash_average` is `(Σ player, Σ info of player, 2 * bound * √(arity * epochs)) / epochs`,
which is `scale * √(arity * epochs) / epochs` when every infoset has `arity` actions. -/
def Spec.scale (spec : Spec I E P) : Nat := 2 * spec.bound * spec.rules.infos.length

/-- Whether `exploit ≤ scale * √(arity * epochs) / epochs`, decided in exact arithmetic: both sides of
`exploit * epochs ≤ scale * √(arity * epochs)` are squared, unless the left is negative. -/
def Spec.within (spec : Spec I E P) (exploit : ℚ) (epochs : Nat) : Bool :=
  exploit ≤ 0 || (exploit * epochs) * (exploit * epochs) ≤ (spec.scale * spec.scale * (spec.arity * epochs) : Nat)

/-- The bound to six decimal places, from an integer square root. -/
def Spec.limit (spec : Spec I E P) (epochs : Nat) : ℚ :=
  (spec.scale * Nat.sqrt (spec.arity * epochs * 1000000000000) : Nat) / (1000000 * epochs : Nat)

/-- Run vanilla CFR for `epochs` epochs and report on its average strategy. The exploitability is the best pure
deviation's gain, which no theorem yet ties to `Extensive.exploit`. -/
def Spec.report (spec : Spec I E P) (epochs : Nat) (exact : Bool) : IO Bool := do
  let memory  := solve spec.rules spec.tree epochs
  let average := memory.average spec.rules
  let exploit := exploit spec.rules spec.tree average.get
  let value   := spec.tree.value spec.rules average.get spec.first
  let holds   := spec.within exploit epochs
  IO.println s!"epochs         T = {epochs}"
  IO.println s!"exploitability ε = {decimal exploit} = {fraction exploit exact}"
  IO.println s!"bound            = {decimal (spec.limit epochs)}   ({spec.scale} √({spec.arity} T) / T)"
  IO.println s!"value to player 0 = {decimal value} = {fraction value exact}"
  IO.println s!"                    ({spec.name} is worth {spec.worth} = {decimal spec.worth})"
  IO.println s!"(ε T)² ≤ {spec.scale}² · {spec.arity} T : {holds}"
  return holds

/-- `lake exe <game> [epochs] [exact]`: exit code 0 when the exploitability after every reported number of epochs is
within the proved bound. Exact vanilla CFR can roughly double the digits of its regrets every few epochs, so the
default stops at 32. -/
def Spec.main (spec : Spec I E P) (args : List String) : IO UInt32 := do
  let epochs := (args.head?.bind String.toNat?).getD 32
  let exact  := args.contains "exact"
  let mut holds := true
  for t in [1, 2, 4, 8, 16] do
    if t < epochs then
      holds := (← spec.report t exact) && holds
      IO.println ""
  holds := (← spec.report epochs exact) && holds
  return if holds then 0 else 1

end Compute
