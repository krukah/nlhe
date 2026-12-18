import Compute.Exploit
import Mccfr.Example.Leduc.Spot
import Mccfr.Example.Leduc.Legal
import Mccfr.Example.Leduc.Edge
import Mccfr.Example.Leduc.Strength
namespace Compute.Leduc

local notation "ℚ" => Rat

open Example.Leduc (Spot Card Edge strength)

/-- Player 0 is paid `amount`, player 1 pays it. -/
def
  paid
    (amount : ℚ)
    (player : Fin 2)
  :
    ℚ
  :=
    if player = 0 then amount else -amount

/-- The stronger hand wins `stake` from the weaker; equal hands split. -/
def
  showdown
    (stake           : ℚ)
    (mine            : Fin 3)
    (hers            : Fin 3)
    (board           : Fin 3)
  :
    Tree Spot Edge (Fin 2)
  :=
    .leaf (paid
      (if strength hers board < strength mine board then stake
       else if strength mine board < strength hers board then -stake
       else 0))

/-- A decision at `spot`: what follows each action. -/
def
  branch
    (spot : Spot)
    (next : Fin 3 → Tree Spot Edge (Fin 2))
  :
    Tree Spot Edge (Fin 2)
  :=
    .move spot fun edge => next (Sum.elim (fun _ => 1) id edge)

/-- One betting round of bets of `size`, each player in for `stake`: player 0 checks or bets, a bet may be raised
once, a fold loses what the folder put in, and a close hands what each is in for, and how the round closed, to
`closed`. -/
def
  round
    (mine       : Fin 3)
    (hers       : Fin 3)
    (board      : Option (Option (Bool × Bool) × Fin 3))
    (stake      : Nat)
    (size       : Nat)
    (closed     : Nat → Option (Bool × Bool) → Tree Spot Edge (Fin 2))
  :
    Tree Spot Edge (Fin 2)
  :=
    branch ⟨0, 0, mine, board⟩ fun opened =>
      if opened = 1
      then
        branch ⟨1, 0, hers, board⟩ fun checked =>
          if checked = 1
          then closed stake none
          else
            branch ⟨0, 1, mine, board⟩ fun faced =>
              if faced = 0 then .leaf (paid (-stake))
              else if faced = 1 then closed (stake + size) (some (true, false))
              else
                branch ⟨1, 2, hers, board⟩ fun capped =>
                  if capped = 0 then .leaf (paid (stake + size : Nat))
                  else closed (stake + 2 * size) (some (true, true))
      else
        branch ⟨1, 1, hers, board⟩ fun faced =>
          if faced = 0 then .leaf (paid stake)
          else if faced = 1 then closed (stake + size) (some (false, false))
          else
            branch ⟨0, 2, mine, board⟩ fun capped =>
              if capped = 0 then .leaf (paid (-(stake + size : Nat)))
              else closed (stake + 2 * size) (some (false, true))

/-- The six cards: three ranks in two suits. -/
def
  cards
  :
    List Card
  :=
    [0, 1, 2].flatMap fun rank => [0, 1].map fun suit => (rank, suit)

/-- The first hole card: each of the six equally likely. -/
def
  first
  :
    Edge → ℚ
  :=
    Sum.elim (fun _ => 1 / 6) (fun _ => 0)

/-- One of the cards other than `mine` and `hers`, each equally likely: five of them, or four. -/
def
  deal
    (mine : Card)
    (hers : Card)
  :
    Edge → ℚ
  :=
    Sum.elim
      (fun card =>
        if card ≠ mine ∧ card ≠ hers
        then 1 / (if mine = hers then 5 else 4)
        else 0)
      (fun _ => 0)

/-- The second round, after the first closed as `line` with each player in for `stake`: chance deals the board, and
bets are four. -/
def
  river
    (mine      : Card)
    (hers      : Card)
    (line      : Option (Bool × Bool))
    (stake     : Nat)
  :
    Tree Spot Edge (Fin 2)
  :=
    .roll (deal mine hers) (Sum.elim
      (fun board =>
        if board ≠ mine ∧ board ≠ hers
        then
          round mine.1 hers.1 (some (line, board.1)) stake 4 fun total _ =>
            showdown total mine.1 hers.1 board.1
        else .leaf (paid 0))
      (fun _ => .leaf (paid 0)))

/-- One deal of the hole cards, played out: an ante of one, bets of two and then four. -/
def
  hand
    (mine : Card)
    (hers : Card)
  :
    Tree Spot Edge (Fin 2)
  :=
    round mine.1 hers.1 none 1 2 fun total line =>
      river mine hers line total

/-- Leduc hold'em: chance deals each player a hole card, then the hand is played. -/
def
  tree
  :
    Tree Spot Edge (Fin 2)
  :=
    .roll first (Sum.elim
      (fun mine => .roll (deal mine mine) (Sum.elim
        (fun hers => if hers ≠ mine then hand mine hers else .leaf (paid 0))
        (fun _ => .leaf (paid 0))))
      (fun _ => .leaf (paid 0)))

/-- What a player holding `rank` did in the first round, as the board reports how it closed, most recent first. -/
def
  opening
    (player : Fin 2)
    (rank   : Fin 3)
  :
    Option (Option (Bool × Bool) × Fin 3) → List (Spot × Edge)
  | none                         => []
  | some (none,                _) => [(⟨player, 0, rank, none⟩, .inr 1)]
  | some (some (false, false), _) =>
    if player = 0
    then [(⟨0, 0, rank, none⟩, .inr 2)]
    else [(⟨1, 1, rank, none⟩, .inr 1)]
  | some (some (true,  false), _) =>
    if player = 0
    then [(⟨0, 1, rank, none⟩, .inr 1), (⟨0, 0, rank, none⟩, .inr 1)]
    else [(⟨1, 0, rank, none⟩, .inr 2)]
  | some (some (false, true),  _) =>
    if player = 0
    then [(⟨0, 2, rank, none⟩, .inr 1), (⟨0, 0, rank, none⟩, .inr 2)]
    else [(⟨1, 1, rank, none⟩, .inr 2)]
  | some (some (true,  true),  _) =>
    if player = 0
    then [(⟨0, 1, rank, none⟩, .inr 2), (⟨0, 0, rank, none⟩, .inr 1)]
    else [(⟨1, 2, rank, none⟩, .inr 1), (⟨1, 0, rank, none⟩, .inr 2)]

/-- What `spot`'s player did earlier in its round, before the `earlier` rounds. -/
def
  within
    (spot    : Spot)
    (earlier : List (Spot × Edge))
  :
    List (Spot × Edge)
  :=
    if spot.player = 0 ∧ spot.bets = 1 then (⟨0, 0, spot.rank, spot.board⟩, .inr 1) :: earlier
    else if spot.player = 0 ∧ spot.bets = 2 then (⟨0, 0, spot.rank, spot.board⟩, .inr 2) :: earlier
    else if spot.player = 1 ∧ spot.bets = 2 then (⟨1, 0, spot.rank, spot.board⟩, .inr 2) :: earlier
    else earlier

/-- Every way the board can stand: not yet dealt, or how the first round closed and the board's rank. -/
def
  boards
  :
    List (Option (Option (Bool × Bool) × Fin 3))
  :=
    none :: ([none, some (false, false), some (true, false), some (false, true), some (true, true)].flatMap fun line =>
      [0, 1, 2].map fun rank => some (line, rank))

/-- Leduc hold'em's infosets, edges and players, listed. -/
def
  rules
  :
    Rules Spot Edge (Fin 2)
  where
    infos   := [0, 1].flatMap fun player => [0, 1, 2].flatMap fun bets => [0, 1, 2].flatMap fun rank =>
      boards.map fun board => ⟨player, bets, rank, board⟩
    edges   := cards.map .inl ++ [.inr 0, .inr 1, .inr 2]
    players := [0, 1]
    menu    := fun spot => ([0, 1, 2].filter fun action => decide (Example.Leduc.Legal spot.bets action)).map .inr
    player  := Spot.player
    past    := fun spot => within spot (opening spot.player spot.rank spot.board)

end Compute.Leduc
