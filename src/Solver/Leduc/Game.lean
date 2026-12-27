import Solver.Game.Game
import Solver.Leduc.State

/-!
Leduc hold'em: one card each, a round of betting, one card up, another round. Two bets cap a round.
-/
namespace Solver.Leduc

open Pack

/-- The seat that folded pays the other what it had put in. -/
private def
  concede
    (who : Fin 2)
    (pot : Fin 2 → Nat)
  :
    Row 2
  :=
    .ofFn fun seat ↦ if seat = who then -(pot who).toFloat else (pot who).toFloat

/-- A pair beats a high card. -/
private def
  strength
    (board : Card)
    (card  : Card)
  :
    Nat
  :=
    if rank card = rank board then 3 else rank card

abbrev
  game
  :
    Game
  :=
    {
      rivals := 1
      State
      Edge
      node := fun
        | .deal => .ofDeals (holes.map (.first · .start)) (.over fun _ ↦ #v[0, 0])
        | .first _ spot => .seat spot.actor
        | .turn hole early =>
          .ofDeals
            (((Array.finRange 6).filter (!hole.contains ·)).map (.second hole · early .start))
            (.over fun _ ↦ #v[0, 0])
        | .second _ _ _ spot => .seat spot.actor
        | .foldFirst _ spot => .over fun _ ↦ concede spot.actor (spot.folded 1 2)
        | .foldSecond _ _ early spot => .over fun _ ↦ concede spot.actor (spot.folded (1 + 2 * early.bets) 4)
        | .show hole board early late => .over fun _ ↦
          settle (1 + 2 * early.bets + 4 * late.bets).toFloat (compare (strength board hole[0]) (strength board hole[1]))
      apply := fun
        | .first hole .start, .check => .first hole .check
        | .first hole spot, .check => .turn hole spot
        | .first hole spot, .call => .turn hole spot
        | .first hole spot, .fold => .foldFirst hole spot
        | .first hole spot, .raise => (spot.raise?.map (.first hole)).getD (.first hole spot)
        | .second hole board early .start, .check => .second hole board early .check
        | .second hole board early spot, .check => .show hole board early spot
        | .second hole board early spot, .call => .show hole board early spot
        | .second hole board early spot, .fold => .foldSecond hole board early spot
        | .second hole board early spot, .raise =>
          (spot.raise?.map (.second hole board early)).getD (.second hole board early spot)
        | state, _ => state
    }

end Solver.Leduc
