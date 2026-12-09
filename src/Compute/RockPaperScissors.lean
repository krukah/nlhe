import Compute.Tree
namespace Compute.RockPaperScissors

local notation "ℚ" => Rat

/-- Rock `0`, paper `1`, scissors `2`: each throw beats the one before it, cyclically. -/
def beats (mine hers : Fin 3) : ℚ :=
  if mine = hers + 1 then 1 else if hers = mine + 1 then -1 else 0

/-- Two infosets, one per player: the row player throws first, and the column player throws without seeing it. -/
def rules : Rules (Fin 2) (Fin 3) (Fin 2) where
  infos   := [0, 1]
  edges   := [0, 1, 2]
  players := [0, 1]
  menu    := fun _ => [0, 1, 2]
  player  := id
  past    := fun _ => []

/-- Rock-paper-scissors as a two-level tree: the row player wins what the column player loses. -/
def tree : Tree (Fin 2) (Fin 3) (Fin 2) :=
  .move 0 fun row => .move 1 fun col => .leaf fun player => if player = 0 then beats row col else -beats row col

end Compute.RockPaperScissors
