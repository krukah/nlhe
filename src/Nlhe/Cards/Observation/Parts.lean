import Nlhe.Cards.Observation
import Nlhe.Cards.Observation.OfHole

namespace Nlhe

namespace Observation

/-- The engine's `Observation::from((pocket, board))`, checking what it asserts. -/
def
  ofHands?
    (pocket : Hand)
    (board  : Hand)
  :
    Option Observation
  :=
    (Hole.ofHand? pocket).bind (ofHole? · board)

/-- Observations are a hole and a board of a street's size, apart. -/
def
  equivParts
  :
    Observation ≃
      {x : Hole × Hand // (Street.ofBoard? x.2.size).isSome ∧ x.1.toHand.overlaps x.2 = false}
  where
    toFun o := ⟨(o.pocket, o.board), o.sizes, o.apart⟩
    invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl

/-- For proofs only. -/
noncomputable instance
  :
    Fintype Observation
  :=
    Fintype.ofEquiv _ equivParts.symm

end Observation
end Nlhe
