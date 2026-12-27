import Solver.Exact.Grain
import Solver.Profile.Source
import Std.Data.HashMap

namespace Solver

variable
  {G : Game}
  {D : Nat}

/-- What each hand is known by at a public state. -/
structure
  Sights
    (source : Source G D)
    (hold   : Holding G)
    (grain  : Grain hold)
  where
    private mk ::
    private root  : G.State
    private table : Std.HashMap hold.Hand (grain.Key × source.code.Secret)

namespace Sights

variable
  {source : Source G D}
  {hold   : Holding G}
  {grain  : Grain hold}

/-- What a hand is known by at `root`, worked out. -/
private def
  work
    (source : Source G D)
    (grain  : Grain hold)
    (root   : G.State)
    (hand   : hold.Hand)
  :
    grain.Key × source.code.Secret
  :=
    (grain.key root hand, source.code.secretOf (hold.put root 0 hand) 0)

/-- Every hand that can be held at `root`. -/
def
  at'
    (source : Source G D)
    (grain  : Grain hold)
    (root   : G.State)
  :
    Sights source hold grain
  :=
    {
      root
      table := (hold.hands root).foldl (fun table hand ↦ table.insert hand (work source grain root hand)) {}
    }

/-- What a hand is known by. One left out of the table is worked out again. -/
def
  of
    (sights : Sights source hold grain)
    (hand   : hold.Hand)
  :
    grain.Key × source.code.Secret
  :=
    (sights.table.get? hand).getD (work source grain sights.root hand)

end Sights
end Solver
