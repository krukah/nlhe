import Solver.Profile.Source
import Solver.Range.Holding

/-!
Local best response, after Lisý and Bowling (2017): how to play one decision against rivals known to follow a
blueprint, when what comes after it is only priced. What it wins is a floor under what the blueprint loses.
-/
namespace Solver

/-- A decision to respond at. -/
structure
  Response
    {G      : Game}
    {D      : Nat}
    (source : Source G D)
  where
    private mk ::
    private hero  : G.Seat
    /-- Each deal the rivals may have had, with its odds. -/
    private deals : Array (G.State × Float)

namespace Response

variable
  {G      : Game}
  {D      : Nat}
  {source : Source G D}

/-- Every way to deal the rivals from their ranges around what the hero holds. -/
def
  at'
    (source : Source G D)
    (hold   : Holding G)
    (hero   : G.Seat)
    (state  : G.State)
    (ranges : Vector (Range hold.Hand) G.seats)
  :
    Response source
  :=
    let start := #[(state, 1.0, [hold.held state hero])]
    let deals := (List.finRange G.seats).foldl (init := start) fun deals seat ↦
      if seat = hero then
        deals
      else
        deals.flatMap fun (state, reach, out) ↦
          ranges[seat].filterMap fun (hand, mass) ↦
            if out.any (hold.clash · hand) then none else some (hold.put state seat hand, reach * mass, hand :: out)
    {
      hero
      deals := deals.map fun (state, reach, _) ↦ (state, reach)
    }

/-- What an action is worth, by the state it leads to: the best way for the hero to play on, against rivals who
play on in the first. -/
def
  value
    [NeZero D]
    (response : Response source)
    (act      : G.State → G.State)
    (seed     : Seed)
  :
    Float
  :=
    let whole := response.deals.foldl (fun sum (_, reach) ↦ sum + reach) 0
    let worth := Vector.ofFn fun way : Fin D ↦
      let picks := Vector.ofFn fun seat ↦ if seat = response.hero then way else 0
      let sum := response.deals.zipIdx.foldl (init := 0) fun sum ((state, reach), nth) ↦
        sum + reach * (source.price { real := act state } picks (seed.nth nth))[response.hero]
      sum / whole
    worth[Row.best worth (Nat.pos_of_neZero D)]

/-- The best edge of a menu. -/
def
  best
    [NeZero D]
    (response : Response source)
    (menu     : Menu G.Edge)
    (seed     : Seed)
  :
    G.Edge
  :=
    menu.edge <| Row.best
      (.ofFn fun i ↦ response.value (G.apply · (menu.edge i)) (seed.nth i))
      menu.some

end Response
end Solver
