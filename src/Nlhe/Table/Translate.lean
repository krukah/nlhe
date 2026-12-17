import Nlhe.Table.Abstraction
import Nlhe.Translate.Translation

namespace Nlhe

namespace Size

/-- The size the empty cell translates to, the engine's `SPR(1, 1)`: the pot. -/
def
  pot
  :
    Size
  :=
    .spr 5

/-- A raise of `chips` into `pot` on `street` at `depth`, translated onto the regime's cell: the
engine's `Size::translate`. Opening cells read big blinds, the rest pot fractions. A cell with no
lattice translates to the pot, as the engine's empty grid does. -/
def
  translate
    (r         : Regime)
    (chips     : Chips)
    (pot       : Chips)
    (street    : Street)
    (depth     : Nat)
    (t         : Translation)
    (u         : ℚ)
  :
    Translated Size Chips
  :=
    let axis : Option (ℚ × List (ℚ × Size)) := match r.grid street depth with
      | none => none
      | some (.opening cells) => some ((chips : ℚ) / bigBlind, cells.map fun i => ((blinds i : ℚ), .bbs i))
      | some (.postflop pool) =>
        some ((chips : ℚ) / pot, pool.map fun i => (((Odds.pool i).numer : ℚ) / (Odds.pool i).denom, .spr i))
    match axis.bind fun (x, pairs) => (Lattice.ofList? pairs).map (x, ·) with
    | none => .snap Size.pot
    | some (x, l) => t.resolve x l chips u

end Size

namespace Game

variable
  {n : Nat}

/-- The abstract edge an observed action translates to: the engine's `Game::translate`. Past the
raise cap a raise snaps to the nearest edge, or shoves; an off-grid raise at or past the stack
is a shove. -/
def
  translate
    (g     : Game n)
    (r     : Regime)
    (a     : Action)
    (depth : Nat)
    (t     : Translation)
    (u     : ℚ)
  :
    Translated Edge Action
  :=
    match a with
    | .fold => .snap .fold
    | .check => .snap .check
    | .draw _ => .snap .draw
    | .call _ | .blind _ => .snap .call
    | .shove _ => .snap .shove
    | .raise chips =>
      if Edge.raises r g.street depth = [] then
        .snap (if chips ≥ g.toShove then .shove else g.snapToEdge r chips maxRaiseRepeats)
      else match Size.translate r chips g.pot g.street depth t u with
        | .snap s => .snap (.ofSize s)
        | .free c => if c ≥ g.toShove then .snap .shove else .free (.raise c)

end Game
end Nlhe
