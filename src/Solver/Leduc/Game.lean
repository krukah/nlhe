import Solver.Trainer

/-!
Leduc hold'em: one card each, a round of betting, one card up, another round. Two bets cap a round.
-/
namespace Solver.Leduc

/-- Six cards, two of each rank. -/
abbrev
  Card
  :=
    Fin 6

/-- Jack, queen, king. -/
abbrev
  Rank
  :=
    Fin 3

def
  rank
    (card : Card)
  :
    Rank
  :=
    ⟨card / 2, by omega⟩

inductive
  Edge
  where
  | fold
  | check
  | call
  | raise
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- How a round of betting stands, while it lasts. -/
inductive
  Spot
  where
  | start
  | check
  | bet
  | checkBet
  | betRaise
  | checkBetRaise
  deriving DecidableEq, Repr, Hashable

namespace Spot

def
  bets
  :
    Spot → Nat
  | .start => 0
  | .check => 0
  | .bet => 1
  | .checkBet => 1
  | .betRaise => 2
  | .checkBetRaise => 2

def
  actor
  :
    Spot → Fin 2
  | .start => 0
  | .check => 1
  | .bet => 1
  | .checkBet => 0
  | .betRaise => 0
  | .checkBetRaise => 1

/-- One more bet, while the round allows it. -/
def
  raise?
  :
    Spot → Option Spot
  | .start => some .bet
  | .check => some .checkBet
  | .bet => some .betRaise
  | .checkBet => some .checkBetRaise
  | .betRaise => none
  | .checkBetRaise => none

def
  menu
    (spot : Spot)
  :
    Menu Edge
  :=
    match spot.bets with
    | 0 => ⟨#[.check, .raise], by decide⟩
    | 1 => ⟨#[.fold, .call, .raise], by decide⟩
    | _ => ⟨#[.fold, .call], by decide⟩

/-- What each seat has put in when the actor folds here, in a round whose bets are `size`. -/
def
  folded
    (spot : Spot)
    (base : Nat)
    (size : Nat)
  :
    Fin 2 → Nat
  :=
    fun seat ↦ base + size * spot.bets - (if seat = spot.actor then size else 0)

end Spot

/-- Both hole cards. -/
abbrev
  Hole
  :=
    Vector Card 2

inductive
  State
  where
  | deal
  | first (hole : Hole) (spot : Spot)
  | turn (hole : Hole) (early : Spot)
  | second (hole : Hole) (board : Card) (early : Spot) (spot : Spot)
  | foldFirst (hole : Hole) (spot : Spot)
  | foldSecond (hole : Hole) (board : Card) (early : Spot) (spot : Spot)
  | show (hole : Hole) (board : Card) (early : Spot) (late : Spot)

namespace State

def
  hole
  :
    State → Hole
  | .deal => #v[0, 1]
  | .first hole _ => hole
  | .turn hole _ => hole
  | .second hole _ _ _ => hole
  | .foldFirst hole _ => hole
  | .foldSecond hole _ _ _ => hole
  | .show hole _ _ _ => hole

def
  board?
  :
    State → Option Card
  | .second _ board _ _ => some board
  | .foldSecond _ board _ _ => some board
  | .show _ board _ _ => some board
  | _ => none

/-- The same state, with one seat holding another card. -/
def
  put
    (state : State)
    (seat  : Fin 2)
    (card  : Card)
  :
    State
  :=
    match state with
    | .deal => .deal
    | .first hole spot => .first (hole.set seat card) spot
    | .turn hole early => .turn (hole.set seat card) early
    | .second hole board early spot => .second (hole.set seat card) board early spot
    | .foldFirst hole spot => .foldFirst (hole.set seat card) spot
    | .foldSecond hole board early spot => .foldSecond (hole.set seat card) board early spot
    | .show hole board early late => .show (hole.set seat card) board early late

end State

/-- Every pair of distinct cards. -/
def
  holes
  :
    Array Hole
  :=
    (Array.finRange 6).flatMap fun a ↦ (Array.finRange 6).filterMap fun b ↦ if a = b then none else some #v[a, b]

/-- The seat that folded pays the other what it had put in. -/
def
  concede
    (who : Fin 2)
    (pot : Fin 2 → Nat)
  :
    Row 2
  :=
    .ofFn fun seat ↦ if seat = who then -(pot who).toFloat else (pot who).toFloat

/-- A pair beats a high card. -/
def
  strength
    (board : Card)
    (card  : Card)
  :
    Nat
  :=
    if rank card = rank board then 3 else rank card

/-- What a showdown for `stake` pays. -/
def
  settle
    (stake : Nat)
    (order : Ordering)
  :
    Row 2
  :=
    match order with
    | .gt => #v[stake.toFloat, -stake.toFloat]
    | .lt => #v[-stake.toFloat, stake.toFloat]
    | .eq => #v[0, 0]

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
          settle (1 + 2 * early.bets + 4 * late.bets) (compare (strength board hole[0]) (strength board hole[1]))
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

/-- What everyone sees. -/
structure
  Public
  where
    board  : Option Rank
    first  : Spot
    second : Option Spot
  deriving DecidableEq, Hashable, Repr

/-- Everyone sees the betting and the board's rank. A seat knows its own rank through `blur`. -/
abbrev
  blurred
    (blur : Rank → Rank)
  :
    Encoding game
  :=
    {
      Public
      Secret := Rank
      menu := fun seen ↦ (seen.second.getD seen.first).menu
      publicOf := fun state ↦
        match state with
        | .deal => ⟨none, .start, none⟩
        | .first _ spot => ⟨none, spot, none⟩
        | .foldFirst _ spot => ⟨none, spot, none⟩
        | .turn _ early => ⟨none, early, some .start⟩
        | .second _ board early spot => ⟨some (rank board), early, some spot⟩
        | .foldSecond _ board early spot => ⟨some (rank board), early, some spot⟩
        | .show _ board early late => ⟨some (rank board), early, some late⟩
      secretOf := fun state seat ↦ blur (rank state.hole[seat])
    }

/-- Every rank told apart. -/
abbrev
  code
  :
    Encoding game
  :=
    blurred id

/-- A queen taken for a king. -/
def
  dull
    (rank : Rank)
  :
    Rank
  :=
    if rank = 1 then 2 else rank

abbrev
  coarse
  :
    Encoding game
  :=
    blurred dull

end Solver.Leduc
