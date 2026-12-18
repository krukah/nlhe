import Nlhe.Evaluation.Evaluator
import Nlhe.Evaluation.Evaluator.Ranking
import Nlhe.Evaluation.Evaluator.Highest

namespace Nlhe

/-- Evaluates a hand. Only the empty hand has no strength. -/
def
  Strength.of?
    (h : Hand)
  :
    Option Strength
  :=
    (Evaluator.ranking? h).map fun value => .mk value (Evaluator.kickers h value)

namespace Evaluator

/-- A hand holding a card has a high card. -/
theorem
  isSome_highCard
    {h    : Hand}
    (held : h.size ≠ 0)
  :
    (highCard h).isSome
  :=
    by
    obtain ⟨c, mem⟩ := Finset.card_ne_zero.mp held
    rw [highCard, Option.isSome_map, oak, List.find?_isSome]
    refine ⟨c.rank, by cases c.rank <;> decide, ?_⟩
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    refine ⟨by simp, ?_⟩
    rw [Hand.count_eq]
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨mem, rfl⟩⟩

theorem
  isSome_ranking?
    {h    : Hand}
    (held : h.size ≠ 0)
  :
    (ranking? h).isSome
  :=
    by
    have last : ∀ a b : Option Ranking, b.isSome → (a <|> b).isSome := fun a b some => by
      cases a <;> simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse, some]
    unfold ranking?
    repeat apply last
    exact isSome_highCard held

end Evaluator

/-- Evaluates a hand that holds a card. -/
def
  Strength.of
    (h    : Hand)
    (held : h.size ≠ 0)
  :
    Strength
  :=
    let value := (Evaluator.ranking? h).get (Evaluator.isSome_ranking? held)
    .mk value (Evaluator.kickers h value)

theorem
  Strength.of?_eq
    {h    : Hand}
    (held : h.size ≠ 0)
  :
    Strength.of? h = some (Strength.of h held)
  :=
    by
    obtain ⟨v, eq⟩ := Option.isSome_iff_exists.mp (Evaluator.isSome_ranking? held)
    simp [Strength.of?, Strength.of, eq]

end Nlhe
