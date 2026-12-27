import Solver.Exact.Sights
import Solver.Profile.Lens

/-!
Hands told apart by the cards themselves. A solve that stops at the next deal sees one board, so what every
hand is known by can be worked out once, before it starts.
-/
namespace Solver

variable
  {G : Game}
  {D : Nat}

@[reducible]
private def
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
private def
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
