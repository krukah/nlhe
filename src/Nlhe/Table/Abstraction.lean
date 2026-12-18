import Nlhe.Table.Act
import Nlhe.Table.Act.Root
import Nlhe.Betting.Edge
import Nlhe.Betting.Edge.Action
import Nlhe.Betting.Edge.Kind

namespace Nlhe
namespace Game

variable
  {n : Nat}

/-- The edges on offer: each canonical move, a raise fanned out over its `(street, depth)`
cell. `depth` counts the aggressive edges already on this street. -/
def
  choices
    (g     : Game n)
    (r     : Regime)
    (depth : Nat)
  :
    List Edge
  :=
    g.options.flatMap fun
      | .raise _ => Edge.raises r g.street depth
      | a => (Edge.ofAction? a).toList

/-- The exact action an edge stands for here, possibly illegal; `snap` coerces it. A `draw`
edge carries no cards, so it has no action. -/
def
  actionize
    (g : Game n)
    (e : Edge)
  :
    Option Action
  :=
    match e.shape with
    | .fold => some .fold
    | .draw => none
    | .call => some (.call g.toCall)
    | .check => some .check
    | .shove => some (.shove g.toShove)
    | _ => some (.raise (e.chips g.pot))

/-- The grid edge nearest a raise of `chips`; past the raise cap, a shove. -/
def
  snapToEdge
    (g     : Game n)
    (r     : Regime)
    (chips : Chips)
    (depth : Nat)
  :
    Edge
  :=
    (argmin (fun e => ((e.chips g.pot : Int) - (chips : Int)).natAbs) (Edge.raises r g.street depth)).getD .shove

/-- The edge an action coarsens to. A blind reads as a call. -/
def
  edgify
    (g     : Game n)
    (r     : Regime)
    (depth : Nat)
  :
    Action → Edge
  | .fold => .fold
  | .check => .check
  | .draw _ => .draw
  | .call _ | .blind _ => .call
  | .shove _ => .shove
  | .raise chips => g.snapToEdge r chips depth

def
  snapShove
    (g : Game n)
  :
    Action
  :=
    if g.mayShove then .shove g.toShove else if g.mayCall then .call g.toCall else g.passive

/-- A raise at or past the stack, or one the state forbids, is a shove; one under the minimum
is lifted to it. -/
def
  snapRaise
    (g     : Game n)
    (chips : Chips)
  :
    Action
  :=
    if chips ≥ g.toShove || !g.mayRaise then g.snapShove
    else if chips < g.toRaise then .raise g.toRaise
    else .raise chips

/-- A call where allowed, else a shove, else check or fold. -/
def
  snapCall
    (g : Game n)
  :
    Action
  :=
    if g.mayCall then .call g.toCall else if g.mayShove then .shove g.toShove else g.passive

/-- A check where allowed, else a call, else a fold. -/
def
  snapCheck
    (g : Game n)
  :
    Action
  :=
    if g.mayCheck then .check else if g.mayCall then .call g.toCall else .fold

/-- A fold where allowed, else a check. -/
def
  snapFold
    (g : Game n)
  :
    Action
  :=
    if g.mayFold then .fold else .check

/-- The nearest legal action, down the chain raise, shove, call, passive. -/
def
  snap
    (g : Game n)
  :
    Action → Action
  | .raise chips => g.snapRaise chips
  | .shove _ => g.snapShove
  | .call _ => g.snapCall
  | .check => g.snapCheck
  | .fold => g.snapFold
  | a => a

/-- Deals streets while cards are due. -/
def
  dealOut
  :
    Nat → Game n → Game n
  | 0, g => g
  | fuel + 1, g => if g.mustDeal && !g.mustStop then dealOut fuel (g.act (.draw g.runout)) else g

/-- Follows an edge, tolerating a replay that reaches a deal or the end out of step: a choice
edge first deals whatever is due, a `draw` with nothing due changes nothing. Cards come off the
top of the deck; betting never reads them. -/
def
  follow
    (g : Game n)
    (e : Edge)
  :
    Game n
  :=
    if g.mustStop then g
    else if e.isChance then (if g.mustDeal then g.act (.draw g.runout) else g)
    else
      let g := g.dealOut 3
      if g.mustStop then g
      else
        match g.actionize e with
        | some a => g.act (g.snap a)
        | none => g

end Game
end Nlhe
