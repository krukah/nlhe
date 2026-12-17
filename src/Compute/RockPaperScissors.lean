import Compute.Tree
import Mccfr.Normal.Turn
namespace Compute.RockPaperScissors

local notation "ℚ" => Rat

open Normal (Turn)

/-- Rock `0`, paper `1`, scissors `2`: each throw loses to the next, beats the one after and ties itself. -/
def
  beats
    (row : Fin 3)
    (col : Fin 3)
  :
    ℚ
  :=
    if col = row then 0 else if col = row + 1 then -1 else 1

/-- Weighted rock-paper-scissors: a win involving scissors pays two, and any other win pays one. -/
def
  weighted
    (row : Fin 3)
    (col : Fin 3)
  :
    ℚ
  :=
    (if row = 2 then 2 else if col = 2 then 2 else 1) * beats row col

/-- The matrix game's two turns, the row player's then the column player's; the rows are `inl`, the columns `inr`. -/
def
  rules
  :
    Rules (Turn (Fin 3) (Fin 3)) (Fin 3 ⊕ Fin 3) (Turn (Fin 3) (Fin 3))
  where
    infos   := [Turn.row, Turn.col]
    edges   := [.inl 0, .inl 1, .inl 2, .inr 0, .inr 1, .inr 2]
    players := [Turn.row, Turn.col]
    menu    := fun turn => if turn = Turn.row then [.inl 0, .inl 1, .inl 2] else [.inr 0, .inr 1, .inr 2]
    player  := id
    past    := fun _ => []

/-- The row player's reward at a row and a column; nothing off the menus. -/
def
  paid
    (reward : Fin 3 → Fin 3 → ℚ)
  :
    Fin 3 ⊕ Fin 3 → Fin 3 ⊕ Fin 3 → ℚ
  | .inl row, .inr col => reward row col
  | _,        _        => 0

/-- A matrix game as a two-level tree: the row player throws, then the column player throws without seeing it, and
the row player wins what the column player loses. -/
def
  tree
    (reward : Fin 3 → Fin 3 → ℚ)
  :
    Tree (Turn (Fin 3) (Fin 3)) (Fin 3 ⊕ Fin 3) (Turn (Fin 3) (Fin 3))
  :=
    .move Turn.row fun row => .move Turn.col fun col => .leaf fun player =>
      if player = Turn.row then paid reward row col else -paid reward row col

end Compute.RockPaperScissors
