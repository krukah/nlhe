import Nlhe.Cards.Street
import Nlhe.Betting.Grid

namespace Nlhe

/-- A bet-sizing abstraction: which raises exist where. A value passed down, not a process
global, so two regimes can be reasoned about side by side. -/
inductive
  Regime
  where
  | pluribus
  | slumbot
  | taper
  | narrow
  deriving DecidableEq, Repr, Inhabited

namespace Regime

/-- Row within a street: first bet, first raise, every raise after. -/
def
  row
    (depth : Nat)
  :
    Nat
  :=
    min depth 2

def
  pluribusPool
  :
    Street → Nat → List (Fin 10)
  | .pref, 0 => [] | .pref, 1 => [5, 8, 9] | .pref, _ => [5, 8]
  | .flop, 0 => [0, 2, 5, 8] | .flop, 1 => [2, 5] | .flop, _ => [5]
  | .turn, 0 => [1, 2, 5, 8] | .turn, 1 => [5, 8] | .turn, _ => [5]
  | .rive, 0 => [1, 2, 5, 8] | .rive, 1 => [5, 8] | .rive, _ => [5]

/-- Pluribus through the flop, then two turn sizes and one river size. -/
def
  taperPool
  :
    Street → Nat → List (Fin 10)
  | .turn, 0 => [2, 5] | .turn, 1 => [5] | .turn, _ => []
  | .rive, 0 => [5] | .rive, _ => []
  | street, row => pluribusPool street row

/-- Pluribus preflop, then at most two sizes on the flop and turn and one on the river. -/
def
  narrowPool
  :
    Street → Nat → List (Fin 10)
  | .pref, row => pluribusPool .pref row
  | .rive, 0 => [5] | .rive, 1 => [5] | .rive, _ => []
  | _, 0 => [2, 5] | _, _ => [5]

/-- A cell of a Pluribus-shaped table: opens at preflop depth 0, pot fractions elsewhere,
nothing past the raise cap. -/
def
  indexed
    (pool   : Street → Nat → List (Fin 10))
    (street : Street)
    (depth  : Nat)
  :
    Option Grid
  :=
    if depth > maxRaiseRepeats then none
    else if street = .pref ∧ depth = 0 then some (.opening [0, 1, 2, 3])
    else some (.postflop (pool street (row depth)))

/-- The raise menu for one `(street, depth)` cell, or `none` once the raise war is over. -/
def
  grid
  :
    Regime → Street → Nat → Option Grid
  | pluribus, street, depth => indexed pluribusPool street depth
  | taper, street, depth => indexed taperPool street depth
  | narrow, street, depth => indexed narrowPool street depth
  | slumbot, _, depth => if depth > maxRaiseRepeats then none else some (.postflop [2, 5])

def
  sizes
    (r      : Regime)
    (street : Street)
    (depth  : Nat)
  :
    List Size
  :=
    Grid.sizes (r.grid street depth)

end Regime
end Nlhe
