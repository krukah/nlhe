import Nlhe.Cards.Permutation

namespace Nlhe

namespace Permutation

/-- Composition read right to left, as in `Equiv.Perm`: `(p * q).map = p.map ∘ q.map`. -/
instance
  :
    Mul Permutation
  :=
    ⟨fun p q => q.comp p⟩

instance
  :
    One Permutation
  :=
    ⟨identity⟩

instance
  :
    Inv Permutation
  :=
    ⟨inverse⟩

instance
  :
    Group Permutation
  where
    mul_assoc a b c := (comp_assoc c b a).symm
    one_mul        := comp_identity
    mul_one        := identity_comp
    npow           := npowRec
    npow_zero _ := rfl
    npow_succ _ _ := rfl
    zpow           := zpowRec
    zpow_zero' _ := rfl
    zpow_succ' _ _ := rfl
    zpow_neg' _ _ := rfl
    div_eq_mul_inv _ _ := rfl
    inv_mul_cancel := comp_inverse

@[simp]
theorem
  map_mul
    (p    : Permutation)
    (q    : Permutation)
    (suit : Suit)
  :
    (p * q).map suit = p.map (q.map suit)
  :=
    map_comp q p suit

@[simp]
theorem
  map_one
    (suit : Suit)
  :
    (1 : Permutation).map suit = suit
  :=
    map_identity suit

end Permutation
end Nlhe
