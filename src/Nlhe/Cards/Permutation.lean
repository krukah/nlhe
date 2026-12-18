import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Relabel
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Of
import Nlhe.Cards.Hand.Size
import Nlhe.Cards.Hand.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Equiv.Defs

namespace Nlhe

/-- A relabeling of the four suits. There are twenty-four, and a value is its position among
them, so it is one small number at runtime and cannot fail to be a bijection. The engine holds the
four images, `[Suit; 4]`; here they are `map`, read from a table. Its model is
`equivPerm : Permutation ≃* Equiv.Perm Suit`. -/
structure
  Permutation
  where
    index : Fin 24
  deriving DecidableEq, Repr, Inhabited

namespace Permutation

/-- Every relabeling, as the images of clubs, diamonds, hearts, spades, in lexicographic order. -/
def
  table
  :
    Vector (Vector Suit 4) 24
  :=
    #v[
      #v[.c, .d, .h, .s], #v[.c, .d, .s, .h], #v[.c, .h, .d, .s], #v[.c, .h, .s, .d],
      #v[.c, .s, .d, .h], #v[.c, .s, .h, .d], #v[.d, .c, .h, .s], #v[.d, .c, .s, .h],
      #v[.d, .h, .c, .s], #v[.d, .h, .s, .c], #v[.d, .s, .c, .h], #v[.d, .s, .h, .c],
      #v[.h, .c, .d, .s], #v[.h, .c, .s, .d], #v[.h, .d, .c, .s], #v[.h, .d, .s, .c],
      #v[.h, .s, .c, .d], #v[.h, .s, .d, .c], #v[.s, .c, .d, .h], #v[.s, .c, .h, .d],
      #v[.s, .d, .c, .h], #v[.s, .d, .h, .c], #v[.s, .h, .c, .d], #v[.s, .h, .d, .c]]

/-- Where a suit is sent. -/
def
  map
    (p    : Permutation)
    (suit : Suit)
  :
    Suit
  :=
    (table[p.index.val]'p.index.isLt)[suit.toFin.val]'suit.toFin.isLt

/-- All twenty-four. -/
def
  all
  :
    List Permutation
  :=
    (List.range 24).filterMap fun i => if lt : i < 24 then some ⟨⟨i, lt⟩⟩ else none

/-- The relabeling with the given images, if they are four distinct suits. -/
def
  ofImages?
    (images : Vector Suit 4)
  :
    Option Permutation
  :=
    all.find? fun p => table[p.index.val]'p.index.isLt == images

def
  identity
  :
    Permutation
  :=
    ⟨0⟩

private theorem
  isSome_comp
    (p : Permutation)
    (q : Permutation)
  :
    (ofImages? (Vector.ofFn fun i => q.map (p.map (Suit.ofFin i)))).isSome
  :=
    by
    cases p with
    | mk i => cases q with
      | mk j =>
        revert i j
        decide

/-- First one, then the other. -/
def
  comp
    (p : Permutation)
    (q : Permutation)
  :
    Permutation
  :=
    (ofImages? (Vector.ofFn fun i => q.map (p.map (Suit.ofFin i)))).get (isSome_comp p q)

private theorem
  isSome_inverse
    (p : Permutation)
  :
    (all.find? fun q => p.comp q == identity).isSome
  :=
    by
    cases p with
    | mk i =>
      revert i
      decide

/-- The relabeling that undoes this one. -/
def
  inverse
    (p : Permutation)
  :
    Permutation
  :=
    (all.find? fun q => p.comp q == identity).get (isSome_inverse p)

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

/-- A relabeling reaches every suit. -/
theorem
  map_surjective
    (p : Permutation)
  :
    Function.Surjective p.map
  :=
    Finite.injective_iff_surjective.mp fun _ _ => p.map_injective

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
