import Nlhe.Cards.Isomorphism
import Nlhe.Info.Abstraction.UInt16
import Nlhe.Info.Public

namespace Nlhe

instance
  :
    Hashable Hand
  :=
    ⟨fun hand ↦ hash hand.toBits⟩

deriving instance Hashable for Edge
deriving instance Hashable for Action

instance
  {n : Nat}
  {H : Type}
  [Hindsight H]
  :
    Hashable (Public n H)
  :=
    ⟨fun seen ↦ hash seen.key⟩

instance
  :
    Hashable Abstraction
  :=
    ⟨fun bucket ↦ hash bucket.toUInt16⟩

instance
  :
    Hashable Isomorphism
  :=
    ⟨fun iso ↦ hash (iso.toObservation.pocket.toHand.toBits, iso.toObservation.board.toBits)⟩

instance
  :
    Hashable Hole
  :=
    ⟨fun hole ↦ hash hole.toHand.toBits⟩

end Nlhe
