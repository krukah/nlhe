import Nlhe.Betting.Size

namespace Nlhe

/-- The raise menu of one `(street, depth)` cell. The constructor is the axis: big blinds for
an opening spot, pot fractions everywhere else. -/
inductive
  Grid
  where
  | opening (bbs : List (Fin 4))
  | postflop (pool : List (Fin 10))
  deriving DecidableEq, Repr

/-- The sizes a cell holds. No cell, no sizes. -/
def
  Grid.sizes
  :
    Option Grid → List Size
  | none => []
  | some (.opening bbs) => bbs.map .bbs
  | some (.postflop pool) => pool.map .spr

end Nlhe
