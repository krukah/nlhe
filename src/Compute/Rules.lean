/-!
Exact vanilla CFR over the rationals, for running: no Mathlib, no reals. `Mccfr/Compute/` proves that what this
computes, cast to the reals, is the library's CFR.
-/
namespace Compute

/-- What the walk needs to know of the infosets `I`, the edges `E` and the players `P`, as lists it can fold over. -/
structure Rules (I E P : Type) where
  /-- Every infoset. -/
  infos   : List I
  /-- Every edge. -/
  edges   : List E
  /-- Every player. -/
  players : List P
  /-- The edges legal at an infoset. -/
  menu    : I → List E
  /-- The player who acts at an infoset. -/
  player  : I → P
  /-- The choices an infoset's player made to reach it, most recent first. -/
  past    : I → List (I × E)

/-- A list's terms, summed. -/
def sum {A : Type} (list : List A) (term : A → Rat) : Rat :=
  (list.map term).sum

/-- The value stored under `key`, or `none` when there is none. -/
def find {K V : Type} [DecidableEq K] (none : V) (key : K) : List (K × V) → V
  | []                => none
  | (k, value) :: rest => if key = k then value else find none key rest

/-- A rational per edge of every infoset, stored: regrets, weights, a strategy's probabilities. -/
abbrev Table (I E : Type) := List (I × List (E × Rat))

variable {I E P : Type} [DecidableEq I] [DecidableEq E] [DecidableEq P]

/-- The entry at an infoset's edge; zero where nothing is stored. -/
def Table.get (table : Table I E) (info : I) (edge : E) : Rat :=
  find 0 edge (find [] info table)

/-- Store `entry` at every edge of every infoset's menu. -/
def Rules.tabulate (rules : Rules I E P) (entry : I → E → Rat) : Table I E :=
  rules.infos.map fun info => (info, (rules.menu info).map fun edge => (edge, entry info edge))

/-- The positive part. -/
def positive (value : Rat) : Rat :=
  if 0 ≤ value then value else 0

/-- Regret matching over a list of edges: in proportion to positive regret, or uniform when there is none. -/
def matching (menu : List E) (regret : E → Rat) (edge : E) : Rat :=
  if sum menu (fun e => positive (regret e)) = 0
  then 1 / menu.length
  else positive (regret edge) / sum menu (fun e => positive (regret e))

/-- An edge's gain: its value over the policy's expected value. -/
def gain (menu : List E) (policy : E → Rat) (values : E → Rat) (edge : E) : Rat :=
  values edge - sum menu fun e => policy e * values e

/-- The probability that `policy` makes every choice in a history. -/
def reach (policy : I → E → Rat) : List (I × E) → Rat
  | []             => 1
  | choice :: rest => policy choice.1 choice.2 * reach policy rest

end Compute
