import Solver.Profile.Profile
import Solver.Range.Diary
import Solver.Range.Holding
import Solver.Range.Line

namespace Solver.Profile

variable
  {G    : Game}
  {code : Encoding G}

/-- How likely a seat is to play the line's decisions that were its own, were this its hand. -/
private def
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
private def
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

end Solver.Profile
