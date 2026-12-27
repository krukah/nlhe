import Solver.Game.Row

/-!
The six cards that Kuhn and Leduc are played with here, and what a showdown between two of them pays.
-/
namespace Solver.Pack

/-- Six cards, two of each rank. -/
abbrev
  Card
  :=
    Fin 6

/-- Jack, queen, king. -/
abbrev
  Rank
  :=
    Fin 3

def
  rank
    (card : Card)
  :
    Rank
  :=
    ⟨card / 2, by omega⟩

/-- Both hole cards. -/
abbrev
  Hole
  :=
    Vector Card 2

/-- Every pair of distinct cards. -/
def
  holes
  :
    Array Hole
  :=
    (Array.finRange 6).flatMap fun a ↦ (Array.finRange 6).filterMap fun b ↦ if a = b then none else some #v[a, b]

/-- What a showdown for `stake` pays. -/
def
  settle
    (stake : Float)
    (order : Ordering)
  :
    Row 2
  :=
    match order with
    | .gt => #v[stake, -stake]
    | .lt => #v[-stake, stake]
    | .eq => #v[0, 0]

end Solver.Pack
