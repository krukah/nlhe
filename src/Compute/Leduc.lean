import Compute.Exploit
import Mccfr.Example.Leduc.Spot
import Mccfr.Example.Leduc.Strength
namespace Compute.Leduc

local notation "ℚ" => Rat

open Example.Leduc (Spot Card Edge strength)

/-- Player 0 is paid `amount`, player 1 pays it. -/
def paid (amount : ℚ) (player : Fin 2) : ℚ :=
  if player = 0 then amount else -amount

/-- The stronger hand wins `stake` from the weaker; equal hands split. -/
def showdown (stake : ℚ) (mine hers board : Fin 3) : Tree Spot Edge (Fin 2) :=
  .leaf (paid
    (if strength hers board < strength mine board then stake
     else if strength mine board < strength hers board then -stake
     else 0))

/-- A decision at `spot`: one subtree after a pass, another after a bet. -/
def branch (spot : Spot) (passed betted : Tree Spot Edge (Fin 2)) : Tree Spot Edge (Fin 2) :=
  .move spot fun edge => if Sum.elim (fun _ => false) id edge then betted else passed

/-- One betting round, each player in for `stake`: it closes `checked`, `raised` or `checkRaised`, or a fold loses the
stake. -/
def round (mine hers : Fin 3) (board : Option (Option Bool × Fin 3)) (stake : ℚ)
    (checked raised checkRaised : Tree Spot Edge (Fin 2)) : Tree Spot Edge (Fin 2) :=
  branch ⟨0, false, mine, board⟩
    (branch ⟨1, false, hers, board⟩
      checked
      (branch ⟨0, true, mine, board⟩
        (.leaf (paid (-stake)))
        checkRaised))
    (branch ⟨1, true, hers, board⟩
      (.leaf (paid stake))
      raised)

/-- The six cards: three ranks in two suits. -/
def cards : List Card :=
  [0, 1, 2].flatMap fun rank => [0, 1].map fun suit => (rank, suit)

/-- The first hole card: each of the six equally likely. -/
def first : Edge → ℚ :=
  Sum.elim (fun _ => 1 / 6) (fun _ => 0)

/-- One of the cards other than `mine` and `hers`, each equally likely: five of them, or four. -/
def deal (mine hers : Card) : Edge → ℚ :=
  Sum.elim
    (fun card =>
      if card ≠ mine ∧ card ≠ hers
      then 1 / (if mine = hers then 5 else 4)
      else 0)
    (fun _ => 0)

/-- The second round, after the first closed as `line`: chance deals the board, and a raise lifts the stake to
`raised`. -/
def river (mine hers : Card) (line : Option Bool) (stake raised : ℚ) : Tree Spot Edge (Fin 2) :=
  .roll (deal mine hers) (Sum.elim
    (fun board =>
      if board ≠ mine ∧ board ≠ hers
      then
        round mine.1 hers.1 (some (line, board.1)) stake
          (showdown stake  mine.1 hers.1 board.1)
          (showdown raised mine.1 hers.1 board.1)
          (showdown raised mine.1 hers.1 board.1)
      else .leaf (paid 0))
    (fun _ => .leaf (paid 0)))

/-- One deal of the hole cards, played out: an ante of one, raises of two and then four. -/
def hand (mine hers : Card) : Tree Spot Edge (Fin 2) :=
  round mine.1 hers.1 none 1
    (river mine hers none         1 5)
    (river mine hers (some false) 3 7)
    (river mine hers (some true)  3 7)

/-- Leduc hold'em: chance deals each player a hole card, then the hand is played. -/
def tree : Tree Spot Edge (Fin 2) :=
  .roll first (Sum.elim
    (fun mine => .roll (deal mine mine) (Sum.elim
      (fun hers => if hers ≠ mine then hand mine hers else .leaf (paid 0))
      (fun _ => .leaf (paid 0))))
    (fun _ => .leaf (paid 0)))

/-- What a player holding `rank` did in the first round, as the board reports how it closed, most recent first. -/
def opening (player : Fin 2) (rank : Fin 3) : Option (Option Bool × Fin 3) → List (Spot × Edge)
  | none                 => []
  | some (none,       _) => [(⟨player, false, rank, none⟩, .inr false)]
  | some (some false, _) =>
    if player = 0
    then [(⟨0, false, rank, none⟩, .inr true)]
    else [(⟨1, true,  rank, none⟩, .inr true)]
  | some (some true,  _) =>
    if player = 0
    then [(⟨0, true, rank, none⟩, .inr true), (⟨0, false, rank, none⟩, .inr false)]
    else [(⟨1, false, rank, none⟩, .inr true)]

/-- Every way the board can stand: not yet dealt, or how the first round closed and the board's rank. -/
def boards : List (Option (Option Bool × Fin 3)) :=
  none :: ([none, some false, some true].flatMap fun line => [0, 1, 2].map fun rank => some (line, rank))

/-- Leduc hold'em's infosets, edges and players, listed. -/
def rules : Rules Spot Edge (Fin 2) where
  infos   := [0, 1].flatMap fun player => [false, true].flatMap fun facing => [0, 1, 2].flatMap fun rank =>
    boards.map fun board => ⟨player, facing, rank, board⟩
  edges   := cards.map .inl ++ [.inr false, .inr true]
  players := [0, 1]
  menu    := fun _ => [.inr false, .inr true]
  player  := Spot.player
  past    := fun spot =>
    if spot.player = 0 ∧ spot.facing = true
    then (⟨0, false, spot.rank, spot.board⟩, .inr false) :: opening 0 spot.rank spot.board
    else opening spot.player spot.rank spot.board

end Compute.Leduc
