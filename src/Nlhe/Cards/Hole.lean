import Nlhe.Cards.Permutation
import Nlhe.Cards.Permutation.Group
import Nlhe.Cards.Permutation.Image
import Nlhe.Cards.Hand.Iter

namespace Nlhe

/-- A player's two private cards, laid out as in the engine: one `Hand` word holding exactly two
cards. The layout is private; outside this file a hole is its `toHand`, a hand of size two
(`equivHand`). -/
structure
  Hole
  where
    private ofHand ::
    private hand : Hand
    private two  : hand.size = 2

namespace Hole

/-- The engine's `Hand::from(hole)`. -/
def
  toHand
    (h : Hole)
  :
    Hand
  :=
    h.hand

theorem
  size_toHand
    (h : Hole)
  :
    h.toHand.size = 2
  :=
    h.two

theorem
  toHand_injective
  :
    Function.Injective toHand
  :=
    fun a b same => by
      cases a
      cases b
      simp_all [toHand]

@[ext]
theorem
  ext
    {a    : Hole}
    {b    : Hole}
    (same : a.toHand = b.toHand)
  :
    a = b
  :=
    toHand_injective same

instance
  :
    DecidableEq Hole
  :=
    fun a b =>
      if same : a.toHand = b.toHand then isTrue (ext same) else isFalse fun eq => same (eq ▸ rfl)

/-- The engine's `Hole::from(hand)`, which asserts the size. -/
def
  ofHand?
    (h : Hand)
  :
    Option Hole
  :=
    if two : h.size = 2 then some ⟨h, two⟩ else none

/-- Holes are the hands of two cards. -/
def
  equivHand
  :
    Hole ≃ {h : Hand // h.size = 2}
  where
    toFun h := ⟨h.toHand, h.two⟩
    invFun h := ⟨h.1, h.2⟩
    left_inv _ := rfl
    right_inv _ := rfl

/-- For proofs only. -/
noncomputable instance
  :
    Fintype Hole
  :=
    Fintype.ofEquiv _ equivHand.symm

theorem
  ofHand?_toHand
    (h : Hole)
  :
    ofHand? h.toHand = some h
  :=
    by
    simp [ofHand?, size_toHand]
    rfl

theorem
  ofHand?_eq_some
    {h : Hand}
    {v : Hole}
  :
    ofHand? h = some v ↔ v.toHand = h
  :=
    by
    refine ⟨fun eq => ?_, fun eq => eq ▸ ofHand?_toHand v⟩
    unfold ofHand? at eq
    split at eq
    · cases eq
      rfl
    · cases eq

/-- The engine's `Hole::from((a, b))`, for two different cards. -/
def
  ofCards?
    (a : Card)
    (b : Card)
  :
    Option Hole
  :=
    ofHand? ((Hand.ofCard a).union (Hand.ofCard b))

/-- The `i`-th pair off the top of a sorted deck: a placeholder deal for walks that never read
the cards. -/
def
  placeholder
    (i : Fin 26)
  :
    Hole
  :=
    ⟨(Hand.ofCard (Card.ofIndex ⟨2 * i.val, by omega⟩)).union (Hand.ofCard (Card.ofIndex ⟨2 * i.val + 1, by omega⟩)), by
      have ne :
          Card.ofIndex ⟨2 * i.val, by omega⟩
            ≠ Card.ofIndex ⟨2 * i.val + 1, by omega⟩ := fun eq => by
        have := congrArg (·.index.val) eq
        simp at this
      simp [Hand.size, Finset.card_pair ne]⟩

def
  parse?
    (s : String)
  :
    Option Hole
  :=
    (Hand.parse? s).bind ofHand?

/-- Relabelling suits keeps two cards two. -/
instance
  :
    MulAction Permutation Hole
  where
    smul p h := ⟨p.image h.toHand, by
      rw [Permutation.size_image]
      exact h.two⟩
    one_smul _ := ext (Permutation.image_one _)
    mul_smul _ _ _ := ext (Permutation.image_mul _ _ _)

@[simp]
theorem
  toHand_smul
    (p : Permutation)
    (h : Hole)
  :
    (p • h).toHand = p.image h.toHand
  :=
    rfl

/-- The cards low to high. -/
instance
  {m : Type → Type}
  [Monad m]
  :
    ForIn m Hole Card
  :=
    ⟨fun h init f => ForIn.forIn h.toHand init f⟩

instance
  :
    ToString Hole
  :=
    ⟨fun h => toString h.toHand⟩

instance
  :
    Repr Hole
  :=
    ⟨fun h _ => toString h⟩

instance
  :
    Inhabited Hole
  :=
    ⟨placeholder 0⟩

end Hole
end Nlhe
