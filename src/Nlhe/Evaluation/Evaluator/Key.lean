import Nlhe.Evaluation.Evaluator.KeyWord
import Nlhe.Evaluation.Strength.Key

namespace Nlhe

/-! ### The key without the ranking

`Strength.of` builds a `Ranking` and options on the way to one word. `keyNat` computes that word
from the rank-count masks alone, branch for branch with `ranking?`. -/

namespace Evaluator
theorem
  key_of
    (h    : Hand)
    (held : h.size ≠ 0)
  :
    (Strength.of h held).key = keyNat h
  :=
    by
    obtain ⟨v, eq⟩ := Option.isSome_iff_exists.mp (isSome_ranking? held)
    rw [← key_eq h v eq]
    simp [Strength.of, eq]

/-- `Strength.of` straight to its key. -/
private def
  ofKeyNat
    (h    : Hand)
    (held : h.size ≠ 0)
  :
    Strength
  :=
    Strength.ofKey (keyWord h).toNat ⟨Strength.of h held, (key_of h held).trans (toNat_keyWord h).symm⟩

@[csimp]
theorem
  of_eq_ofKeyNat
  :
    @Strength.of = @ofKeyNat
  :=
    by
    funext h held
    exact Strength.key_injective (by rw [ofKeyNat, Strength.key_ofKey, key_of, toNat_keyWord])

theorem
  ranking?_empty
  :
    ranking? Hand.empty = none
  :=
    by
    decide

/-- `Strength.of?` through `Strength.of`. -/
private def
  ofKeyNat?
    (h : Hand)
  :
    Option Strength
  :=
    if held : h.size ≠ 0 then some (Strength.of h held) else none

@[csimp]
theorem
  of?_eq_ofKeyNat?
  :
    @Strength.of? = @ofKeyNat?
  :=
    by
    funext h
    unfold ofKeyNat?
    split
    · next held => exact Strength.of?_eq held
    · next empty =>
      have : h = Hand.empty := Hand.toFinset_injective
        (by
          rw [Hand.toFinset_empty]
          exact Finset.card_eq_zero.mp (Decidable.not_not.mp empty))
      rw [this, Strength.of?, ranking?_empty]
      rfl

end Evaluator

end Nlhe
