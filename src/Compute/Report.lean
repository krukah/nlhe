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
  /-- The game's value to `first`, where it is known in closed form. -/
  worth  : Option ℚ
  /-- How many epochs to run when none are asked for: exact CFR's numbers grow, so a large game wants fewer. -/
  epochs : Nat := 32

variable {I E P : Type} [DecidableEq I] [DecidableEq E] [DecidableEq P]

/-- The bound of `Extensive.isNash_average`, `regretBound / epochs`: every infoset's `2 * bound * √(|menu| * epochs)`,
summed and divided by `epochs`. Each root is taken to six decimal places from below, so this is at most the bound. -/
def Spec.limit (spec : Spec I E P) (epochs : Nat) : ℚ :=
  (sum spec.rules.infos fun info =>
    (2 * spec.bound * Nat.sqrt ((spec.rules.menu info).length * epochs * 1000000000000) : Nat)) /
  (1000000 * epochs : Nat)

/-- Run vanilla CFR for `epochs` epochs and report on its average strategy. The exploitability is the best pure
deviation's gain, which no theorem yet ties to `Extensive.exploit`. -/
def Spec.report (spec : Spec I E P) (epochs : Nat) (exact : Bool) : IO Bool := do
  let memory  := solve spec.rules spec.tree epochs
  let average := memory.average spec.rules
  let exploit := exploit spec.rules spec.tree average.get
  let value   := spec.tree.value spec.rules average.get spec.first
  let limit   := spec.limit epochs
  let holds   := decide (exploit ≤ limit)
  IO.println s!"epochs         T = {epochs}"
  IO.println s!"exploitability ε = {decimal exploit} = {fraction exploit exact}"
  IO.println s!"bound            = {decimal limit}   (Σ info, 2 · {spec.bound} · √(|menu info| T) / T)"
  IO.println s!"value to player 0 = {decimal value} = {fraction value exact}"
  if let some worth := spec.worth then
    IO.println s!"                    ({spec.name} is worth {worth} = {decimal worth})"
  IO.println s!"ε ≤ bound : {holds}"
  return holds

/-- `lake exe <game> [epochs] [exact]`: exit code 0 when the exploitability after every reported number of epochs is
within the proved bound. Exact vanilla CFR can roughly double the digits of its regrets every few epochs, so the
default stops at the spec's `epochs`. -/
def Spec.main (spec : Spec I E P) (args : List String) : IO UInt32 := do
  let epochs := (args.head?.bind String.toNat?).getD spec.epochs
  let exact  := args.contains "exact"
  let mut holds := true
  for t in [1, 2, 4, 8, 16] do
    if t < epochs then
      holds := (← spec.report t exact) && holds
      IO.println ""
  holds := (← spec.report epochs exact) && holds
  return if holds then 0 else 1

end Compute
