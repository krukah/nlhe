import Style

/-!
Exact vanilla CFR over the rationals, for running: no Mathlib, no reals. `Cast/` proves that what this
computes, cast to the reals, is the library's CFR.
-/
namespace Compute

local notation "ℚ" => Rat

/-- What the traversal needs to know of the infosets `I`, the edges `E` and the players `P`, as lists it can fold
over. -/
structure
  Rules
    (I : Type)
    (E : Type)
    (P : Type)
  where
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
def
  sum
    {A    : Type}
    (list : List A)
    (term : A → ℚ)
  :
    ℚ
  :=
    (list.map term).sum

/-- A rational per edge of every infoset, stored: regrets, weights, a strategy's probabilities. -/
abbrev
  Table
    (I : Type)
    (E : Type)
  :=
    List (I × List (E × ℚ))

variable
  {I : Type}
  {E : Type}
  {P : Type}
  [DecidableEq I]
  [DecidableEq E]
  [DecidableEq P]

/-- The entry at an infoset's edge; zero where nothing is stored. -/
def
  Table.get
    (table : Table I E)
    (info  : I)
    (edge  : E)
  :
    ℚ
  :=
    ((List.lookup edge ((List.lookup info table).getD [])).getD 0)

/-- Store `entry` at every edge of every infoset's menu. -/
def
  Rules.tabulate
    (rules : Rules I E P)
    (entry : I → E → ℚ)
  :
    Table I E
  :=
    rules.infos.map fun info => (info, (rules.menu info).map fun edge => (edge, entry info edge))

/-- Regret matching over a list of edges: in proportion to positive regret, or uniform when there is none. -/
def
  matching
    (menu   : List E)
    (regret : E → ℚ)
    (edge   : E)
  :
    ℚ
  :=
    if sum menu (fun e => max (regret e) 0) = 0
    then 1 / menu.length
    else max (regret edge) 0 / sum menu (fun e => max (regret e) 0)

/-- Regret matching at every infoset of a table. -/
def
  Table.matching
    (rules : Rules I E P)
    (table : Table I E)
  :
    Table I E
  :=
    rules.tabulate fun info => Compute.matching (rules.menu info) (table.get info)

/-- An edge's instantaneous regret: its value over the policy's expected value. -/
def
  instantaneousRegret
    (menu   : List E)
    (policy : E → ℚ)
    (values : E → ℚ)
    (edge   : E)
  :
    ℚ
  :=
    values edge - sum menu fun e => policy e * values e

/-- The probability that `policy` makes every choice in a history. -/
def
  reach
    (policy : I → E → ℚ)
  :
    List (I × E) → ℚ
  | []             => 1
  | choice :: rest => policy choice.1 choice.2 * reach policy rest

end Compute
