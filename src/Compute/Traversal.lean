import Compute.Rules
namespace Compute

local notation "ℚ" => Rat

variable
  {I : Type}
  {E : Type}
  [DecidableEq I]
  [DecidableEq E]

/-- Terms gathered by infoset: each entry an infoset and terms at its edges. -/
abbrev
  Terms
    (I : Type)
    (E : Type)
  :=
    List (I × List (E × ℚ))

/-- One traversal's harvest for a player: the value of the tree traversed, and, gathered by infoset, a term per edge of
each of the player's nodes, the others' reach times what the edge leads to. -/
structure
  Traversal
    (I : Type)
    (E : Type)
  where
    value : ℚ
    terms : Terms I E

/-- The terms at an infoset's edge, summed. -/
def
  tally
    (terms : Terms I E)
    (info  : I)
    (edge  : E)
  :
    ℚ
  :=
    sum terms fun entry => if entry.1 = info then sum entry.2 fun term => if term.1 = edge then term.2 else 0 else 0

/-- Add `row` to the terms at `info`: into its entry if there is one, else as a new entry. -/
def
  gather
    (info : I)
    (row  : List (E × ℚ))
  :
    Terms I E → Terms I E
  | []            => [(info, row)]
  | entry :: rest => if entry.1 = info then (info, row ++ entry.2) :: rest else entry :: gather info row rest

/-- Gather every entry of `more` into `terms`. -/
def
  merge
    (terms : Terms I E)
    (more  : Terms I E)
  :
    Terms I E
  :=
    more.foldl (fun gathered entry => gather entry.1 entry.2 gathered) terms

/-- An infoset's counterfactual value at an edge: the traversal's terms there, summed. -/
def
  Traversal.counterfactual
    (traversal : Traversal I E)
    (info      : I)
    (edge      : E)
  :
    ℚ
  :=
    tally traversal.terms info edge

end Compute
