import Nlhe.Cards.Board
import Nlhe.Cards.Board.Cards
import Nlhe.Cards.Board.Seq

namespace Nlhe

namespace Board

/-- A board is a set of a street's size and an order of it. -/
def
  equivSigma
  :
    Board ≃ Σ h : {h : Hand // (Street.ofBoard? h.size).isSome}, Lehmer.Order h.1.size
  where
    toFun b := ⟨⟨b.seq.toHand, b.sized⟩, b.seq.order⟩
    invFun x := ⟨HandSeq.equivSigma.symm ⟨⟨x.1.1, by
      obtain ⟨s, eq⟩ := Option.isSome_iff_exists.mp x.1.2
      rw [← Street.nBoard_of_ofBoard? eq]
      exact s.nBoard_le⟩, x.2⟩, x.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl

end Board
end Nlhe
