import Compute.Exploit
import Mccfr.Example.Kuhn.Spot
namespace Compute.Kuhn

open Example.Kuhn (Spot Edge)

/-- Player 0 is paid `amount`, player 1 pays it. -/
def paid (amount : Rat) (player : Fin 2) : Rat :=
  if player = 0 then amount else -amount

/-- The higher card wins `stake` from the lower. -/
def showdown (stake : Rat) (mine hers : Fin 3) : Tree Spot Edge (Fin 2) :=
  .leaf (paid (if hers < mine then stake else -stake))

/-- A decision at `spot`: one subtree after a pass, another after a bet. -/
def branch (spot : Spot) (passed betted : Tree Spot Edge (Fin 2)) : Tree Spot Edge (Fin 2) :=
  .move spot fun edge => if Sum.elim (fun _ => false) id edge then betted else passed

/-- One deal, played out: player 0 holds `mine` and player 1 holds `hers`; each has anted one chip. -/
def hand (mine hers : Fin 3) : Tree Spot Edge (Fin 2) :=
  branch ⟨0, mine, false⟩
    (branch ⟨1, hers, false⟩
      (showdown 1 mine hers)
      (branch ⟨0, mine, true⟩
        (.leaf (paid (-1)))
        (showdown 2 mine hers)))
    (branch ⟨1, hers, true⟩
      (.leaf (paid 1))
      (showdown 2 mine hers))

/-- The six deals of two distinct cards, equally likely. -/
def odds : Edge → Rat :=
  Sum.elim (fun cards => if cards.1 = cards.2 then 0 else 1 / 6) (fun _ => 0)

/-- Kuhn poker: chance deals the cards, then the hand is played. -/
def tree : Tree Spot Edge (Fin 2) :=
  .roll odds (Sum.elim (fun cards => hand cards.1 cards.2) (fun _ => .leaf (paid 0)))

/-- Kuhn poker's infosets, edges and players, listed. -/
def rules : Rules Spot Edge (Fin 2) where
  infos   := [
    ⟨0, 0, false⟩, ⟨0, 0, true⟩, ⟨0, 1, false⟩, ⟨0, 1, true⟩, ⟨0, 2, false⟩, ⟨0, 2, true⟩,
    ⟨1, 0, false⟩, ⟨1, 0, true⟩, ⟨1, 1, false⟩, ⟨1, 1, true⟩, ⟨1, 2, false⟩, ⟨1, 2, true⟩]
  edges   := [
    .inl (0, 0), .inl (0, 1), .inl (0, 2),
    .inl (1, 0), .inl (1, 1), .inl (1, 2),
    .inl (2, 0), .inl (2, 1), .inl (2, 2),
    .inr false, .inr true]
  players := [0, 1]
  menu    := fun _ => [.inr false, .inr true]
  player  := Spot.player
  past    := fun spot =>
    if spot.player = 0 ∧ spot.facing = true
    then [(⟨0, spot.card, false⟩, .inr false)]
    else []

end Compute.Kuhn
