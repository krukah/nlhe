import Style
namespace Nlhe

/-- Stack sizes and bet amounts. A `Nat`, so a negative stack or pot is unrepresentable. -/
abbrev
  Chips
  :=
    Nat

/-- `omega` over chip arithmetic, which it cannot read through the `Chips` alias. -/
macro "chips" : tactic => `(tactic| (
  (try unfold Chips at *)
  omega))

/-- Starting stack: 100bb. -/
def
  buyin
  :
    Chips
  :=
    200

def
  bigBlind
  :
    Chips
  :=
    2

def
  smallBlind
  :
    Chips
  :=
    1

/-- Raises on one street before the grid closes and only a shove remains. -/
def
  maxRaiseRepeats
  :
    Nat
  :=
    3

/-- Edges one packed path word holds: 5 bits apiece in 64. -/
def
  maxPathEdges
  :
    Nat
  :=
    12

/-- Preflop opens, in big blinds. -/
def
  opens
  :
    Vector Chips 4
  :=
    #v[2, 3, 4, 5]

/-- The pot-relative raise pool, as `(numerator, denominator)`. Every grid selects from it. -/
def
  raises
  :
    Vector (Nat × Nat) 10
  :=
    #v[(1, 4), (1, 3), (1, 2), (2, 3), (3, 4), (1, 1), (5, 4), (3, 2), (2, 1), (3, 1)]

/-- First element minimizing `f`; ties keep the earliest. -/
def
  argmin
    {α : Type}
    (f : α → Nat)
  :
    List α → Option α
  | [] => none
  | x :: xs => some (xs.foldl (fun best y => if f y < f best then y else best) x)

end Nlhe
