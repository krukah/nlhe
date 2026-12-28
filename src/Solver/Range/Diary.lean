import Style

namespace Solver

/-- What the hero itself really played at some decisions of a line, where it did not follow the blueprint: how
often each hand would have done as it did. -/
abbrev
  Diary
    (Hand : Type)
  :=
    Nat → Option (Hand → Float)

end Solver
