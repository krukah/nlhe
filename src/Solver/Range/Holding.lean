import Solver.Game.Game
import Solver.Range.Range

namespace Solver

/-- The cards of a game that only one seat sees. Changing a seat's hand leaves everything public as it is. -/
structure
  Holding
    (G : Game)
  where
    Hand  : Type
    [handEq : DecidableEq Hand]
    [handHash : Hashable Hand]
    /-- Every hand the public cards leave. -/
    hands : G.State → Array Hand
    held  : G.State → G.Seat → Hand
    put   : G.State → G.Seat → Hand → G.State
    /-- Whether two seats cannot hold these at once. -/
    clash : Hand → Hand → Bool

namespace Holding

attribute [instance] handEq handHash

variable
  {G    : Game}
  (hold : Holding G)

/-- Every seat dealt from its range. The hands are drawn together, and all again when two clash, so they come
as often as the ranges have them. A seat whose range is empty keeps its hand, and so does everyone after too
many clashes. -/
def
  deal
    (state  : G.State)
    (ranges : Vector (Range hold.Hand) G.seats)
    (keep   : G.Seat → Bool)
    (seed   : Seed)
  :
    G.State
  :=
    let rec
      go
      :
        Nat → G.State
      | 0 => state
      | tries + 1 =>
        let hands := Vector.ofFn fun seat ↦
          let own := hold.held state seat
          if keep seat then own else (ranges[seat].draw ((seed.nth tries).nth seat)).getD own
        let clear :=
          (List.finRange G.seats).all fun a ↦
            (List.finRange G.seats).all fun b ↦ b ≤ a || !hold.clash hands[a] hands[b]
        if clear then
          Fin.foldl _ (fun state seat ↦ hold.put state seat hands[seat]) state
        else
          go tries
    go 64

end Holding
end Solver
