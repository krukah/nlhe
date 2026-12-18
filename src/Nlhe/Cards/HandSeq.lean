import Nlhe.Cards.Lehmer
import Nlhe.Cards.Lehmer.Order

namespace Nlhe

/-- The engine's `HandSeq`: at most five cards in an order, laid out as the set, a `Hand` word, and
the order, a `Lehmer` byte below the set's size factorial. A type keeps an order exactly when it
holds a `Lehmer`: forgetting it is `toHand`, and `equivSigma` splits a sequence into its set and
its order. -/
structure
  HandSeq
  where
    private ofParts ::
    private hand  : Hand
    private perm  : Lehmer
    private small : hand.size ≤ 5
    private fits  : perm.toNat < hand.size.factorial
  deriving DecidableEq

namespace HandSeq

/-- The set, order forgotten: the engine's `hand()`. -/
def
  toHand
    (s : HandSeq)
  :
    Hand
  :=
    s.hand

/-- The order: the engine's `perm()`. -/
def
  order
    (s : HandSeq)
  :
    Lehmer.Order s.toHand.size
  :=
    ⟨s.perm, s.fits⟩

theorem
  size_le
    (s : HandSeq)
  :
    s.toHand.size ≤ 5
  :=
    s.small

/-- The cards in order: the engine's `cards()`. -/
def
  toList
    (s : HandSeq)
  :
    List Card
  :=
    s.perm.arrange s.hand

/-- A sequence is its set and an order of it. -/
def
  equivSigma
  :
    HandSeq ≃ Σ h : {h : Hand // h.size ≤ 5}, Lehmer.Order h.1.size
  where
    toFun s := ⟨⟨s.toHand, s.small⟩, s.order⟩
    invFun x := ⟨x.1.1, x.2.1, x.1.2, x.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl

@[ext]
theorem
  ext
    {a     : HandSeq}
    {b     : HandSeq}
    (hand  : a.toHand = b.toHand)
    (order : a.order.1 = b.order.1)
  :
    a = b
  :=
    by
    obtain ⟨_, _, _, _⟩ := a
    obtain ⟨_, _, _, _⟩ := b
    change _ = _ at hand order
    subst hand order
    rfl

theorem
  perm_toList
    (s : HandSeq)
  :
    s.toList.Perm s.toHand.cards
  :=
    Lehmer.perm_arrange s.hand s.order

theorem
  nodup_toList
    (s : HandSeq)
  :
    s.toList.Nodup
  :=
    s.perm_toList.nodup_iff.mpr (Hand.nodup_cards _)

theorem
  length_toList
    (s : HandSeq)
  :
    s.toList.length = s.toHand.size
  :=
    by
    rw [s.perm_toList.length_eq, Hand.length_cards]

theorem
  toHand_eq
    (s : HandSeq)
  :
    s.toHand = .ofList s.toList
  :=
    (Lehmer.ofList_eq_of_perm s.perm_toList).symm

/-- Distinct cards in the order given: the engine's `FromIterator<Card>`. -/
def
  ofList
    (l     : List Card)
    (nodup : l.Nodup)
    (short : l.length ≤ 5)
  :
    HandSeq
  :=
    ⟨.ofList l, .of l, by
      rw [← Hand.length_cards, ← (Lehmer.perm_cards nodup).length_eq]
      exact short, by
      have len : (Hand.ofList l).size = l.length := by
        rw [← Hand.length_cards, ← (Lehmer.perm_cards nodup).length_eq]
      rw [Lehmer.toNat, Lehmer.toNat_of short, len]
      exact Lehmer.code_lt l⟩

@[simp]
theorem
  toList_ofList
    (l     : List Card)
    (nodup : l.Nodup)
    (short : l.length ≤ 5)
  :
    (ofList l nodup short).toList = l
  :=
    Lehmer.arrange_of nodup short

theorem
  order_eq
    (s : HandSeq)
  :
    s.order.1 = .of s.toList
  :=
    (Lehmer.of_arrange s.hand s.small s.order).symm

@[simp]
theorem
  ofList_toList
    (s : HandSeq)
  :
    ofList s.toList s.nodup_toList (s.length_toList ▸ s.size_le) = s
  :=
    ext (toHand_eq s).symm (order_eq s).symm

/-- Sequences are the lists of at most five distinct cards. -/
def
  equivList
  :
    HandSeq ≃ {l : List Card // l.Nodup ∧ l.length ≤ 5}
  where
    toFun s := ⟨s.toList, s.nodup_toList, s.length_toList ▸ s.size_le⟩
    invFun l := ofList l.1 l.2.1 l.2.2
    left_inv := ofList_toList
    right_inv _ := Subtype.ext (toList_ofList _ _ _)

end HandSeq
end Nlhe
