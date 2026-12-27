import Solver.Depth
import Solver.Range
import Solver.Trainer

/-!
Unsafe real-time solving, as Pluribus plays: every hand dealt afresh from the ranges the blueprint gives, and
the game solved from a public state down to a horizon.
-/
namespace Solver

/-- The decision a solve is for: who makes it, the state the solve starts from, and the edges played since. No
card is dealt between them. -/
structure
  Entry
    (G : Game)
  where
    hero : G.Seat
    root : G.State
    line : List G.Edge := []

/-- A live solve, before a tree has been grown. -/
structure
  Subgame
    {G      : Game}
    {D      : Nat}
    (source : Source G D)
    (hold   : Holding G)
  where
    entry  : Entry G
    /-- What everyone may hold at the entry's root, the hero included. -/
    ranges : Vector (Range hold.Hand) G.seats
    /-- The deals to look past. -/
    deals  : Nat := 0
    /-- The source tells hands apart as far as that. -/
    within : ∀ most ∈ source.holds, deals ≤ most := by simp
    seed   : Seed := ⟨0⟩
    extra  : Nat := 31

/-- What a solve makes of one edge. -/
structure
  Reaped
    (Edge : Type)
  where
    edge   : Edge
    policy : Float
    value  : Float
    regret : Float

/-- What a solve makes of the decision it was for. -/
structure
  Harvest
    (Edge : Type)
  where
    visits : Nat
    reaped : Array (Reaped Edge)

namespace Subgame

variable
  {G       : Game}
  {D       : Nat}
  [NeZero D]
  {source  : Source G D}
  {hold    : Holding G}
  (subgame : Subgame source hold)

/-- The public states of the entry's line with the edges played there, and where it ends. -/
def
  walk
  :
    Array ((Depth.code source).Public × (Depth.game source).Edge) × Depth.State G D
  :=
    let start : Depth.State G D := { inner := subgame.entry.root, left := subgame.deals, phase := .play }
    subgame.entry.line.foldl (init := (#[], start)) fun (past, state) edge ↦
      (past.push ((Depth.code source).publicOf state, .game edge), (Depth.game source).apply state (.game edge))

/-- Every hand is dealt afresh. The others always train against the hero's whole range, since they cannot see
its hand. The hero trains the hand it really has half the time, since that is the one it must play. -/
def
  root
    (walker : G.Seat)
    (seed   : Seed)
  :
    Depth.State G D
  :=
    let hero := subgame.entry.hero
    let live := walker = hero && seed.uniform < 0.5
    Depth.enter
      (hold.deal subgame.entry.root subgame.ranges (fun seat ↦ live && seat = hero) (seed.nth 0))
      subgame.deals

def
  trainer
  :
    Trainer (Depth.code source)
  :=
    {
      root := subgame.root
      rule := { regrets := .summed, weights := .linear }
      sampling := .external
      guide := .following _ subgame.walk.1
      extra := subgame.extra
      seed := subgame.seed
    }

/-- Nothing learnt, over the blueprint's average. -/
def
  start
  :
    Ledger (Depth.code source)
  :=
    .over (source.blueprint.freeze.through (Depth.lens source))

/-- So many trees. -/
def
  solve
    (trees : Nat)
  :
    Ledger (Depth.code source)
  :=
    subgame.trainer.solve trees start

/-- As many trees as fit in a time. -/
def
  spend
    (millis : Nat)
  :
    BaseIO (Ledger (Depth.code source))
  :=
    subgame.trainer.spend millis start

/-- The decision, for a seat that sees `secret`. -/
def
  info
    (secret : source.code.Secret)
  :
    (Depth.code source).Info
  :=
    ((Depth.code source).publicOf subgame.walk.2, secret)

/-- What `ledger` makes of the decision for a seat that sees `secret`, or `none` if no tree came to it. -/
def
  harvest
    (ledger : Ledger (Depth.code source))
    (secret : source.code.Secret)
  :
    Option (Harvest G.Edge)
  :=
    let info := subgame.info secret
    let cell := ledger.profile info
    if cell.visits = 0 then
      none
    else
      let policy := ledger.profile.average info
      let values := cell.values
      some {
        visits := cell.visits
        reaped := (Array.finRange _).filterMap fun i ↦
          match (Depth.code source).edge info i with
          | .game edge => some { edge, policy := policy.mass[i], value := values[i], regret := cell.regret[i] }
          | .pick _ => none
      }

end Subgame
end Solver
