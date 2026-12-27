import Solver.Game.Game

namespace Solver

/-- Actions off a game's menus, and what a blueprint is told in place of each. -/
structure
  Detours
    (G : Game)
  where
    Off     : Type
    [offEq : DecidableEq Off]
    [offHash : Hashable Off]
    /-- The state the action leads to. -/
    augment : G.State → Off → G.State
    standin : Off → G.Edge
    /-- Whether the action is so close to its stand-in that a menu need not offer both. -/
    near    : Off → Bool

attribute [instance] Detours.offEq Detours.offHash

end Solver
