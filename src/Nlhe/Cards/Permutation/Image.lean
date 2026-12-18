import Nlhe.Cards.Permutation.Group
import Nlhe.Cards.Hand.Relabel.Contains

namespace Nlhe

namespace Permutation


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
