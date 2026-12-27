import Mathlib.Algebra.Order.Field.Rat
import Nlhe.Table.Abstraction
import Nlhe.Translate.Translation
import Solver.Seed

/-!
Reading an action that was really taken as an edge of the grid. A bet within a twentieth of what an edge bets
here is that edge. One that is further from them all strays, and is placed by a `Translation`.
-/
namespace Nlhe
namespace Game

variable
  {n : Nat}

/-- What an edge bets here, once it is made legal, if it bets at all. -/
def
  bets?
    (g : Game n)
    (e : Edge)
  :
    Option Chips
  :=
    match (g.actionize e).map g.snap with
    | some (.raise chips) => some chips
    | some (.shove chips) => some chips
    | _ => none

/-- The edge that a raise of `chips` really is: the closest within tolerance, each taken at what it bets here.
A minimum raise can make several alike, and then it is the largest. -/
def
  size?
    (g     : Game n)
    (r     : Regime)
    (chips : Chips)
    (depth : Nat)
  :
    Option Edge
  :=
    let goal := min chips g.toShove
    let near : List (Edge × Chips) := (Edge.raises r g.street depth ++ [Edge.shove]).filterMap fun e ↦
      (g.bets? e).bind fun size ↦
        let gap := max size goal - min size goal
        if 20 * gap ≤ max g.pot size then some (e, gap) else none
    (near.foldl (init := (none : Option (Edge × Chips))) fun
      | none, next => some next
      | some best, next => if next.2 ≤ best.2 then some next else some best).map (·.1)

/-- The edge a raise of `chips` is placed at. All-in is an anchor too, since without it an overbet of any size
reads as the largest raise on the grid. An edge is anchored at the whole chips it bets. -/
def
  place
    (g     : Game n)
    (r     : Regime)
    (chips : Chips)
    (depth : Nat)
    (t     : Translation)
    (u     : ℚ)
  :
    Edge
  :=
    let unit : Chips :=
      match r.grid g.street depth with
      | some (.opening _) => bigBlind
      | _ => g.pot
    let scale := fun chips : Chips ↦ (chips : ℚ) / unit
    let below := ((Edge.raises r g.street depth).map fun e ↦ (scale (e.chips g.pot), e)).filter
      (·.1 < scale g.toShove)
    let once := below.foldr (fun pair kept ↦ if kept.any (·.1 = pair.1) then kept else pair :: kept) []
    match Lattice.ofList? (once ++ [(scale g.toShove, Edge.shove)]) with
    | none => .shove
    | some lattice =>
      match t.resolve (scale chips) lattice () u with
      | .snap e => e
      | .free _ => .shove

/-- Whether an action is one that no edge of the menu comes to. -/
def
  strays
    (g     : Game n)
    (r     : Regime)
    (a     : Action)
    (depth : Nat)
  :
    Bool
  :=
    match a with
    | .raise chips => (g.size? r chips depth).isNone
    | _ => false

/-- The edge an action reads as. A raise that strays is placed by `t`, or at the nearest edge of the street's
last cell where the menu has no sizes left. The draw that a random policy takes is named by the state and the
raise, so one bet reads as one edge however often it is replayed. -/
def
  approximate
    (g     : Game n)
    (r     : Regime)
    (t     : Translation)
    (a     : Action)
    (depth : Nat)
  :
    Edge
  :=
    match a with
    | .raise chips =>
      (g.size? r chips depth).getD <|
        if (Edge.raises r g.street depth).isEmpty then
          g.place r chips maxRaiseRepeats .snap 0
        else
          let word := (Solver.Seed.key ⟨0⟩ (g.pot, g.ticker, g.dealer.val, chips)).word
          g.place r chips depth t ((word.toNat : ℚ) / 2 ^ 64)
    | a => g.edgify r depth a

/-- This state as training would hold it, had the raise out of `before` been its on-tree edge: the menus that
follow a size off the grid are not ones a blueprint has seen. Itself when the two disagree on who acts. -/
def
  retold
    (g      : Game n)
    (before : Game n)
    (e      : Edge)
  :
    Game n
  :=
    if e.isAggro then
      match before.actionize e with
      | some a =>
        let told := before.act (before.snap a)
        if told.turn = g.turn then told else g
      | none => g
    else
      g

/-- What an edge means here, chosen as if this were `told`. The answer to an all-in is itself all-in, so where
the bet was only told as one, that answer is a call. -/
def
  reply
    (g    : Game n)
    (told : Game n)
    (e    : Edge)
  :
    Edge
  :=
    if e.isShove && g.mayCall && !told.mayCall then .call else e

end Game
end Nlhe
