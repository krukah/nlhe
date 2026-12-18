import Nlhe.Cfr.Gridded
import Nlhe.Table.Snap
import Nlhe.Table.Snap.Legal
import Nlhe.Table.Termination
import Nlhe.Table.Termination.Act
import Nlhe.Table.Termination.Act.Before
import Nlhe.Table.Termination.Measure

/-! The bet-grid game ends: every edge on a menu is a legal action of the exact game, which
lowers `Game.rank`. -/

namespace Nlhe
namespace Node

variable
  {r : Regime}
  {n : Nat}

theorem
  dealOut_idle
    (g    : Game n)
    (idle : g.mustDeal = false)
  :
    ∀ fuel, g.dealOut fuel = g
  | 0 => rfl
  | _ + 1 => by simp [Game.dealOut, idle]

theorem
  actionize_some
    (g      : Game n)
    {e      : Edge}
    (chance : e.isChance = false)
  :
    ∃ a, g.actionize e = some a ∧ (∀ c, a ≠ .draw c) ∧ ∀ c, a ≠ .blind c
  :=
    by
    rw [Edge.isChance_eq] at chance
    unfold Game.actionize
    cases shape : e.shape <;> simp_all [Edge.Shape.isChance]

/-- No raise size is a deal. -/
private theorem
  isChance_of_mem_raises
    {e      : Edge}
    {r      : Regime}
    {street : Street}
    {depth  : Nat}
    (mem    : e ∈ Edge.raises r street depth)
  :
    e.isChance = false
  :=
    by
    obtain ⟨size, -, rfl⟩ := List.mem_map.mp mem
    cases size <;> simp [Edge.ofSize, Edge.isChance_eq, Edge.Shape.isChance]

/-- No action but a deal names a deal edge. -/
private theorem
  isChance_of_mem_ofAction?
    {a     : Action}
    {e     : Edge}
    (dealt : ∀ c, a ≠ .draw c)
    (mem   : e ∈ (Edge.ofAction? a).toList)
  :
    e.isChance = false
  :=
    by
    cases a <;> simp_all [Edge.ofAction?, Edge.isChance_eq, Edge.Shape.isChance]

/-- What a choice menu offers: no deal, and nothing while a blind is owed. -/
theorem
  mem_choices
    {g     : Game n}
    {depth : Nat}
    {e     : Edge}
    (stop  : g.mustStop = false)
    (deal  : g.mustDeal = false)
    (mem   : e ∈ g.choices r depth)
  :
    e.isChance = false ∧ g.mustPost = false
  :=
    by
    unfold Game.choices Game.options at mem
    simp only [stop, deal, Bool.false_eq_true, ↓reduceIte] at mem
    cases post : g.mustPost
    · refine ⟨?_, rfl⟩
      simp only [post, Bool.false_eq_true, ↓reduceIte] at mem
      obtain ⟨a, offered, from_a⟩ := List.mem_flatMap.mp mem
      cases a with
      | draw cards => simp at offered
      | raise chips => exact isChance_of_mem_raises from_a
      | _ => exact isChance_of_mem_ofAction? (by simp) from_a
    · simp [post, Edge.ofAction?] at mem

end Node
end Nlhe
