import Solver.Trainer

/-!
Kuhn poker with two suits, so that a showdown can tie.
-/
namespace Solver.Kuhn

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
  | check
  | bet
  | call
  | fold
  deriving DecidableEq, Repr, Inhabited, Hashable

/-- How the betting stands. -/
inductive
  Spot
  where
  | start
  | check
  | bet
  | checkBet
  deriving DecidableEq, Repr, Hashable

inductive
  State
  where
  | deal
  | play (hole : Vector Card 2) (spot : Spot)
  | fold (who : Fin 2)
  | show (hole : Vector Card 2) (stake : Float)

/-- What a showdown for `stake` pays. -/
def
  settle
    (stake : Float)
    (order : Ordering)
  :
    Row 2
  :=
    match order with
    | .gt => #v[stake, -stake]
    | .lt => #v[-stake, stake]
    | .eq => #v[0, 0]

/-- Every pair of distinct cards. -/
def
  holes
  :
    Array (Vector Card 2)
  :=
    (Array.finRange 6).flatMap fun a ↦ (Array.finRange 6).filterMap fun b ↦ if a = b then none else some #v[a, b]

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
        | .deal => .ofDeals (holes.map (.play · .start)) (.over fun _ ↦ #v[0, 0])
        | .play _ .start => .seat 0
        | .play _ .check => .seat 1
        | .play _ .bet => .seat 1
        | .play _ .checkBet => .seat 0
        | .fold who => .over fun _ ↦ .ofFn fun seat ↦ if seat = who then -1 else 1
        | .show hole stake => .over fun _ ↦ settle stake (compare (rank hole[0]) (rank hole[1]))
      apply := fun
        | .play hole .start, .check => .play hole .check
        | .play hole .start, .bet => .play hole .bet
        | .play hole .check, .check => .show hole 1
        | .play hole .check, .bet => .play hole .checkBet
        | .play hole .bet, .call => .show hole 2
        | .play hole .checkBet, .call => .show hole 2
        | .play _ .bet, .fold => .fold 1
        | .play _ .checkBet, .fold => .fold 0
        | state, _ => state
    }

def
  Spot.menu
  :
    Spot → Menu Edge
  | .start => ⟨#[.check, .bet], by decide⟩
  | .check => ⟨#[.check, .bet], by decide⟩
  | .bet => ⟨#[.fold, .call], by decide⟩
  | .checkBet => ⟨#[.fold, .call], by decide⟩

/-- Everyone sees the betting, and each seat its own rank. -/
abbrev
  code
  :
    Encoding game
  :=
    {
      Public := Spot
      Secret := Rank
      menu := Spot.menu
      publicOf := fun
        | .play _ spot => spot
        | _ => .start
      secretOf := fun
        | .play hole _, seat => rank hole[seat]
        | .show hole _, seat => rank hole[seat]
        | _, _ => 0
    }

/-- How often an average policy takes an edge at an information set. -/
def
  odds
    (profile : Profile code)
    (spot    : Spot)
    (rank    : Rank)
    (edge    : Edge)
  :
    Float
  :=
    profile.odds (spot, rank) (· = edge)

end Solver.Kuhn
