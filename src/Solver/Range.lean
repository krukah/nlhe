import Solver.Profile

/-!
What each seat may hold, as the others see it: how likely it was, hand by hand, to have played the line it did.
-/
namespace Solver

/-- Hands, and how likely each is, up to scale. -/
abbrev
  Range
    (Hand : Type)
  :=
    Array (Hand × Float)

namespace Range

variable
  {Hand : Type}

def
  total
    (range : Range Hand)
  :
    Float
  :=
    range.foldl (fun sum held ↦ sum + held.2) 0

/-- A hand drawn by its mass, if any has some. -/
def
  draw
    (range : Range Hand)
    (seed  : Seed)
  :
    Option Hand
  :=
    let whole := range.total
    if 0 < whole then
      let mark := seed.uniform * whole
      let start : Float × Option Hand := (0, none)
      (range.foldl (init := start) fun (sum, found) (hand, mass) ↦
        if sum ≤ mark && 0 < mass then (sum + mass, some hand) else (sum + mass, found)).2
    else
      none

/-- The same hands, their masses summing to one. -/
def
  normalize
    (range : Range Hand)
  :
    Range Hand
  :=
    let whole := range.total
    if 0 < whole then range.map fun (hand, mass) ↦ (hand, mass / whole) else range

end Range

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

/-- A hand as its hero saw it: the decisions made so far, oldest first, and where they led. Cards that the
hero cannot see may be any. -/
structure
  Line
    (G : Game)
  where
    hero  : G.Seat
    steps : Array (G.State × G.Edge) := #[]
    head  : G.State

namespace Line

variable
  {G : Game}

/-- One more decision. -/
def
  play
    (line : Line G)
    (edge : G.Edge)
  :
    Line G
  :=
    {
      hero := line.hero
      steps := line.steps.push (line.head, edge)
      head := G.apply line.head edge
    }

/-- A deal, or anything else that nobody chose. -/
def
  move
    (line : Line G)
    (head : G.State)
  :
    Line G
  :=
    { line with head }

end Line

/-- What the hero itself really played at some decisions of a line, where it did not follow the blueprint: how
often each hand would have done as it did. -/
abbrev
  Diary
    (Hand : Type)
  :=
    Nat → Option (Hand → Float)

namespace Profile

variable
  {G    : Game}
  {code : Encoding G}

/-- How likely a seat is to play the line's decisions that were its own, were this its hand. -/
def
  reach
    (profile : Profile code)
    (hold    : Holding G)
    (line    : Line G)
    (seat    : G.Seat)
    (hand    : hold.Hand)
    (diary   : Diary hold.Hand := fun _ ↦ none)
  :
    Float
  :=
    (line.steps.foldl (init := (1, 0)) fun (reach, nth) (state, edge) ↦
      if (G.node state).who? = some seat then
        let odds :=
          match diary nth with
          | some wrote => wrote hand
          | none => profile.odds (code.infoOf (hold.put state seat hand) seat) (G.same state edge)
        (reach * odds, nth + 1)
      else
        (reach, nth + 1)).1

/-- What a seat holds, as the others see it. The hero knows that nobody else holds its own cards. -/
def
  range
    (profile : Profile code)
    (hold    : Holding G)
    (line    : Line G)
    (diary   : Diary hold.Hand := fun _ ↦ none)
    (seat    : G.Seat)
  :
    Range hold.Hand
  :=
    let own := hold.held line.head line.hero
    (hold.hands line.head).filterMap fun hand ↦
      if seat ≠ line.hero && hold.clash own hand then
        none
      else
        some (hand, profile.reach hold line seat hand (if seat = line.hero then diary else fun _ ↦ none))

/-- What every seat holds. -/
def
  ranges
    (profile : Profile code)
    (hold    : Holding G)
    (line    : Line G)
    (diary   : Diary hold.Hand := fun _ ↦ none)
  :
    Vector (Range hold.Hand) G.seats
  :=
    .ofFn (profile.range hold line diary)

end Profile
end Solver
