import Nlhe.Cards.Observation.OfHole
import Nlhe.Info.Abstraction

namespace Nlhe

/-- The bucket each hand is known by. -/
abbrev
  Buckets
  :=
    Observation → Abstraction

/-- The bucket of a hole on a board. Cards that overlap are no hand, and are lumped together. -/
def
  Buckets.of
    (buckets : Buckets)
    (hole    : Hole)
    (board   : Hand)
  :
    Abstraction
  :=
    match Observation.ofHole? hole board with
    | some seen => buckets seen
    | none => .mk .pref ⟨0, by decide⟩

end Nlhe
