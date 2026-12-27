import Nlhe.Cards.Card.Parse
import Nlhe.Evaluation.Evaluator.Eval
import Nlhe.Evaluation.Strength.Order
import Nlhe.History.Arrangement.OfList
import Nlhe.Solve.Respond
import Std.Data.HashMap

/-!
One board, small enough that every hand on it can be bucketed, and the turn of a single-raised pot on it, checked
to the button.
-/
namespace Nlhe
namespace Runout

def
  parse
    (s : String)
  :
    List Card
  :=
    (Card.parseAll? s).getD []

def
  turn
  :
    List Card
  :=
    parse "8c5dTc2h"

/-- The hands of a board, by how many others they beat there. -/
def
  ranked
    (board : Hand)
  :
    List (Isomorphism × Abstraction)
  :=
    let hands := (HandIterator.of 2 board).toList.toArray.map fun hand ↦
      (((Strength.of? (hand.union board)).map Strength.key).getD 0, hand)
    let sorted := hands.qsort fun a b ↦ a.1 < b.1 || (a.1 = b.1 && a.2.toBits < b.2.toBits)
    sorted.toList.zipIdx.filterMap fun ((_, hand), rank) ↦ do
      let seen ← Observation.ofHands? hand board
      let bucket := rank * 32 / sorted.size
      if h : bucket < seen.street.nAbstractions then some (.of seen, .mk seen.street ⟨bucket, h⟩) else none

/-- Thirty-two buckets on each street of the board and on every river. -/
def
  table
    (_ : Unit)
  :
    Std.HashMap Isomorphism Abstraction
  :=
    let rivers := (Hand.ofList turn).complement.cards.map (· :: turn)
    let work := ([[], turn.take 3, turn] ++ rivers).map fun board ↦ Task.spawn fun _ ↦ ranked (.ofList board)
    .ofList (work.flatMap Task.get)

/-- No board but this is known. The hands of any other are one bucket on each street, the last. -/
def
  buckets
    (table : Std.HashMap Isomorphism Abstraction)
  :
    Buckets
  :=
    fun seen ↦
      (table.get? (.of seen)).getD <| .mk seen.street ⟨seen.street.nAbstractions - 1, by cases seen.street <;> decide⟩

/-- Hold'em on the engine's grid, between two. -/
@[reducible]
def
  code
    (table : Std.HashMap Isomorphism Abstraction)
  :
    Solver.Encoding (holdem .pluribus 1)
  :=
    gridded .pluribus 1 Myopic (buckets table)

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
def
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
    dealt (.ofNat 2 bets.length) (hole ++ "8c5dTc2h") bets

/-- The button's decision on a river it was checked to, after the turn's `bets`. -/
def
  river
    (hole : String)
    (bets : List Action)
  :
    Option (Witness 2)
  :=
    dealt 0 (hole ++ "8c5dTc2hKs") (bets ++ [.check])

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
        match seen 0 (nuts ++ "8c5dTc2hKs") line with
        | none => []
        | some w =>
          let g := w.head
          let raise := g.snap (.raise (g.toRaise + (seed.nth 0).below (2 * g.pot)))
          let legal := [.check, .call g.toCall, raise, .shove g.toShove].filter g.isAllowed
          match g.turn, legal[((seed.nth 1).below (legal.length - 1)).val]? with
          | .choice seat, some action => w.withPov (.choice seat) :: go fuel (seed.nth 2) (line ++ [action])
          | _, _ => []
    go 64 seed []

end Runout
end Nlhe
