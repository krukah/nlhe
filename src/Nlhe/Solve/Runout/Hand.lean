import Nlhe.History.Arrangement.OfList
import Nlhe.History.Witness.Replay
import Nlhe.Solve.Runout.Board
import Solver.Game.Seed

/-!
One board, small enough that every hand on it can be bucketed, and the turn of a single-raised pot on it, checked
to the button.
-/
namespace Nlhe.Runout

def
  nuts
  :
    String
  :=
    "ThTd"

def
  air
  :
    String
  :=
    "7s3h"

/-- A hand of this board from one seat's view, if it is a legal one. -/
def
  seen
    (seat    : Fin 2)
    (cards   : String)
    (actions : List Action)
  :
    Option (Witness 2)
  :=
    do
      let reveals ← Arrangement.ofList? (parse cards)
      Witness.tryArrange (.choice seat) reveals actions

/-- To the turn, checked to the button, which then bets first. -/
private def
  dealt
    (seat  : Fin 2)
    (cards : String)
    (bets  : List Action)
  :
    Option (Witness 2)
  :=
    do
      let opened := Game.root.act (← Game.root.actionize (.opening 1))
      let line := [← Game.root.actionize (.opening 1), ← opened.actionize .call]
      seen seat cards (line ++ [.check, .check, .check] ++ bets)

/-- The decision after `bets`, for whoever is to act, with `hole`. -/
def
  facing
    (hole : String)
    (bets : List Action)
  :
    Option (Witness 2)
  :=
    dealt (.ofNat 2 bets.length) (hole ++ board) bets

/-- The button's decision on a river it was checked to, after the turn's `bets`. -/
def
  river
    (hole : String)
    (bets : List Action)
  :
    Option (Witness 2)
  :=
    dealt 0 (hole ++ board ++ "Ks") (bets ++ [.check])

/-- Every decision of a hand played at random on this board, with raises of any size at all. -/
def
  wander
    (seed : Solver.Seed)
  :
    List (Witness 2)
  :=
    let rec
      go
      :
        Nat → Solver.Seed → List Action → List (Witness 2)
      | 0, _, _ => []
      | fuel + 1, seed, line =>
        match seen 0 (nuts ++ board ++ "Ks") line with
        | none => []
        | some w =>
          let g := w.head
          let raise := g.snap (.raise (g.toRaise + (seed.nth 0).below (2 * g.pot)))
          let legal := [.check, .call g.toCall, raise, .shove g.toShove].filter g.isAllowed
          match g.turn, legal[((seed.nth 1).below (legal.length - 1)).val]? with
          | .choice seat, some action => w.withPov (.choice seat) :: go fuel (seed.nth 2) (line ++ [action])
          | _, _ => []
    go 64 seed []

end Nlhe.Runout
