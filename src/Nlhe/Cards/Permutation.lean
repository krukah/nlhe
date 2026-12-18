import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Relabel
import Nlhe.Cards.Hand.Suit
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

/-- The relabeling as a permutation of `Suit`. -/
def
  toPerm
    (p : Permutation)
  :
    Equiv.Perm Suit
  :=
    ⟨p.map, p.inverse.map, map_inverse p, map_map_inverse p⟩

theorem
  toPerm_injective
  :
    Function.Injective toPerm
  :=
    fun _ _ same =>
      ext fun suit => congrArg (fun σ : Equiv.Perm Suit => σ suit) same

/-- `toPerm` as a group homomorphism. -/
def
  toPermHom
  :
    Permutation →* Equiv.Perm Suit
  where
    toFun    := toPerm
    map_one' := Equiv.ext map_one
    map_mul' p q := Equiv.ext (map_mul p q)

def
  equivFin
  :
    Permutation ≃ Fin 24
  :=
    ⟨index, mk, fun _ => rfl, fun _ => rfl⟩

instance
  :
    Fintype Permutation
  :=
    Fintype.ofEquiv _ equivFin.symm

theorem
  toPerm_bijective
  :
    Function.Bijective toPerm
  :=
    by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨toPerm_injective, ?_⟩
    rw [Fintype.card_perm, Suit.card, Fintype.card_congr equivFin, Fintype.card_fin]
    rfl

theorem
  mem_all
  :
    ∀ p : Permutation, p ∈ all
  :=
    by
    intro ⟨i⟩
    revert i
    decide

theorem
  map_eq_table
    (p : Permutation)
    (u : Suit)
  :
    p.map u = (table[p.index.val]'p.index.isLt)[u.toFin.val]'u.toFin.isLt
  :=
    rfl

/-- The relabeling with the given images, when they are four distinct suits. -/
theorem
  ofImages?_ofFn
    (f   : Suit → Suit)
    (inj : Function.Injective f)
  :
    ∃ p, ofImages? (Vector.ofFn fun i => f (Suit.ofFin i)) = some p ∧ ∀ u, p.map u = f u
  :=
    by
    have rows :
        ∀ p : Permutation, (table[p.index.val]'p.index.isLt == Vector.ofFn fun i => f (Suit.ofFin i)) = true ↔
          ∀ u, p.map u = f u := by
      intro p
      rw [beq_iff_eq, Vector.ext_iff]
      constructor
      · intro same u
        have := same u.toFin.val u.toFin.isLt
        rw [Vector.getElem_ofFn] at this
        rw [map_eq_table, this]
        simp
      · intro maps i lt
        rw [Vector.getElem_ofFn]
        have := maps (Suit.ofFin ⟨i, lt⟩)
        rw [map_eq_table] at this
        simp only [Suit.toFin_ofFin] at this
        exact this
    obtain ⟨p, hp⟩ := toPerm_bijective.2 (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj))
    have maps : ∀ u, p.map u = f u := fun u => congrArg (fun σ : Equiv.Perm Suit => σ u) hp
    cases found : ofImages? (Vector.ofFn fun i => f (Suit.ofFin i)) with
    | none =>
      exfalso
      rw [ofImages?, List.find?_eq_none] at found
      exact absurd ((rows p).mpr maps) (by simpa using found p (mem_all p))
    | some q =>
      refine ⟨q, rfl, (rows q).mp ?_⟩
      rw [ofImages?] at found
      have holds := List.find?_some found
      exact holds

/-- The twenty-four relabelings are the permutation group of the suits. -/
noncomputable def
  equivPerm
  :
    Permutation ≃* Equiv.Perm Suit
  :=
    MulEquiv.ofBijective toPermHom toPerm_bijective

/-- Where a card is sent: same rank, relabeled suit. -/
def
  act
    (p : Permutation)
    (c : Card)
  :
    Card
  :=
    Card.of c.rank (p.map c.suit)

theorem
  act_injective
    (p : Permutation)
  :
    Function.Injective p.act
  :=
    fun a b same => by
      rw [Card.eq_iff] at same ⊢
      simp only [act, Card.rank_of, Card.suit_of] at same
      exact ⟨same.1, p.map_injective same.2⟩

/-- Relabels every card of a hand by one shift per suit: the engine's `permutation.image(&hand)`. -/
def
  image
    (p : Permutation)
    (h : Hand)
  :
    Hand
  :=
    h.relabel p.map

theorem
  toFinset_image
    (p : Permutation)
    (h : Hand)
  :
    (p.image h).toFinset = h.toFinset.image p.act
  :=
    Hand.toFinset_relabel _ _

@[simp]
theorem
  image_one
    (h : Hand)
  :
    (1 : Permutation).image h = h
  :=
    Hand.toFinset_injective (by
      rw [toFinset_image]
      ext c
      simp [act])

theorem
  image_mul
    (p   : Permutation)
    (q   : Permutation)
    (h   : Hand)
  :
    (p * q).image h = p.image (q.image h)
  :=
    Hand.toFinset_injective (by
      rw [toFinset_image, toFinset_image, toFinset_image, Finset.image_image]
      congr 1
      funext c
      simp [act])

theorem
  size_image
    (p : Permutation)
    (h : Hand)
  :
    (p.image h).size = h.size
  :=
    by
    rw [Hand.size, Hand.size, toFinset_image, Finset.card_image_of_injective _ p.act_injective]

theorem
  image_inv_image
    (p : Permutation)
    (h : Hand)
  :
    p⁻¹.image (p.image h) = h
  :=
    by
    rw [← image_mul, inv_mul_cancel, image_one]

theorem
  image_union
    (p   : Permutation)
    (a   : Hand)
    (b   : Hand)
  :
    p.image (a.union b) = (p.image a).union (p.image b)
  :=
    Hand.toFinset_injective (by simp only [toFinset_image, Hand.toFinset_union, Finset.image_union])

end Permutation
end Nlhe
