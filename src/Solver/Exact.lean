import Solver.Range
import Solver.Source
import Std.Data.HashMap

/-!
Hands told apart by the cards themselves. A solve that stops at the next deal sees one board, so what every
hand is known by can be worked out once, before it starts.
-/
namespace Solver

/-- How finely a solve tells hands apart, beyond what its source does. -/
structure
  Grain
    {G    : Game}
    (hold : Holding G)
  where
    Key : Type
    [keyEq : DecidableEq Key]
    [keyHash : Hashable Key]
    key : G.State → hold.Hand → Key

namespace Grain

attribute [instance] keyEq keyHash

/-- Only as the source does. -/
@[reducible]
def
  byBucket
    {G    : Game}
    (hold : Holding G)
  :
    Grain hold
  :=
    {
      Key := Unit
      key := fun _ _ ↦ ()
    }

/-- Every hand by itself. -/
@[reducible]
def
  byHand
    {G    : Game}
    (hold : Holding G)
  :
    Grain hold
  :=
    {
      Key := hold.Hand
      key := fun _ hand ↦ hand
    }

end Grain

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
    root  : G.State
    table : Std.HashMap hold.Hand (grain.Key × source.code.Secret)

namespace Sights

variable
  {source : Source G D}
  {hold   : Holding G}
  {grain  : Grain hold}

/-- What a hand is known by at `root`, worked out. -/
def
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

@[reducible]
def
  Encoding.exact
    {source : Source G D}
    {hold   : Holding G}
    {grain  : Grain hold}
    (sights : Sights source hold grain)
  :
    Encoding G
  :=
    {
      Public := source.code.Public
      Secret := grain.Key × source.code.Secret
      menu := source.code.menu
      publicOf := source.code.publicOf
      secretOf := fun state seat ↦ sights.of (hold.held state seat)
      prior := source.code.prior
    }

/-- The blueprint knows a hand by its bucket. -/
def
  Exact.lens
    {source : Source G D}
    {hold   : Holding G}
    {grain  : Grain hold}
    (sights : Sights source hold grain)
  :
    Lens (Encoding.exact sights) source.code
  :=
    {
      info := fun (seen, _, bucket) ↦ (seen, bucket)
      edge := fun _ i ↦ some i
    }

/-- A source that knows hands by `sights`, which hold for one board. -/
@[reducible]
def
  Source.exact
    (source : Source G D)
    {hold   : Holding G}
    {grain  : Grain hold}
    (sights : Sights source hold grain)
  :
    Source G D
  :=
    {
      code := .exact sights
      blueprint := source.blueprint.through (Exact.lens sights)
      price := source.price
      holds := some 0
    }

end Solver
