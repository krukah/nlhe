import Nlhe.Cards.Permutation

namespace Nlhe

namespace Permutation

@[simp]
theorem
  map_identity
    (suit : Suit)
  :
    identity.map suit = suit
  :=
    by
    cases suit <;> rfl

/-- A relabeling never merges two suits. -/
theorem
  map_injective
    (p    : Permutation)
    {a    : Suit}
    {b    : Suit}
    (same : p.map a = p.map b)
  :
    a = b
  :=
    by
    cases p with
    | mk i =>
      revert same
      cases a <;> cases b <;> revert i <;> decide

@[simp]
theorem
  map_comp
    (p    : Permutation)
    (q    : Permutation)
    (suit : Suit)
  :
    (p.comp q).map suit = q.map (p.map suit)
  :=
    by
    cases p with
    | mk i =>
      cases q with
      | mk j => cases suit <;> revert i j <;> decide

@[simp]
theorem
  map_inverse
    (p    : Permutation)
    (suit : Suit)
  :
    p.inverse.map (p.map suit) = suit
  :=
    by
    cases p with
    | mk i => cases suit <;> revert i <;> decide

@[simp]
theorem
  map_map_inverse
    (p    : Permutation)
    (suit : Suit)
  :
    p.map (p.inverse.map suit) = suit
  :=
    by
    cases p with
    | mk i => cases suit <;> revert i <;> decide

/-- A relabeling is its images: the twenty-four are distinct. -/
theorem
  ext
    {p    : Permutation}
    {q    : Permutation}
    (same : ∀ suit, p.map suit = q.map suit)
  :
    p = q
  :=
    by
    have c := same .c
    have d := same .d
    have h := same .h
    cases p with
    | mk i =>
      cases q with
      | mk j =>
        clear same
        revert c d h
        revert i j
        decide

theorem
  comp_inverse
    (p : Permutation)
  :
    p.comp p.inverse = identity
  :=
    ext fun suit => by simp

theorem
  inverse_comp
    (p : Permutation)
  :
    p.inverse.comp p = identity
  :=
    ext fun suit => by simp

theorem
  comp_assoc
    (p : Permutation)
    (q : Permutation)
    (r : Permutation)
  :
    (p.comp q).comp r = p.comp (q.comp r)
  :=
    ext fun suit => by simp

theorem
  comp_identity
    (p : Permutation)
  :
    p.comp identity = p
  :=
    ext fun suit => by simp

theorem
  identity_comp
    (p : Permutation)
  :
    identity.comp p = p
  :=
    ext fun suit => by simp

-- From here on, composition is known by its lemmas, not by evaluating the table.
attribute [irreducible] comp inverse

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
