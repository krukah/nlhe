import Nlhe.Cards.Hand.Finset

namespace Nlhe

namespace Hand

def
  ofFinset
    (s : Finset Card)
  :
    Hand
  :=
    ofList ((List.finRange 52).map Card.ofIndex |>.filter (· ∈ s))

@[simp]
theorem
  contains_ofFinset
    (s : Finset Card)
    (c : Card)
  :
    (ofFinset s).contains c = decide (c ∈ s)
  :=
    by
    simp only [
      ofFinset,
      contains_ofList,
      List.mem_filter,
      List.mem_map,
      List.mem_finRange,
      true_and,
      decide_eq_true_eq
    ]
    exact decide_eq_decide.mpr
      ⟨fun ⟨_, mem⟩ => by simpa using mem, fun mem => ⟨⟨c.index, Card.ofIndex_index c⟩, by simpa using mem⟩⟩

/-- Hands are sets of cards. -/
def
  equivFinset
  :
    Hand ≃ Finset Card
  where
    toFun  := toFinset
    invFun := ofFinset
    left_inv h := ext fun c => by simp
    right_inv s := Finset.ext fun c => by simp

/-- For proofs only: there are 2^52 hands. -/
noncomputable instance
  :
    Fintype Hand
  :=
    Fintype.ofEquiv _ equivFinset.symm

end Hand
end Nlhe
