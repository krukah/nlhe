import Nlhe.Cfr.Gridded
import Nlhe.Table.Snap
import Nlhe.Table.Termination
import Nlhe.Table.Termination.Act
import Nlhe.Table.Termination.Measure

/-! The bet-grid game ends: every edge on a menu is a legal action of the exact game, which
lowers `Game.rank`. -/

namespace Nlhe
namespace Node

variable
  {r : Regime}
  {n : Nat}

private theorem
  dealOut_idle
    (g    : Game n)
    (idle : g.mustDeal = false)
  :
    ∀ fuel, g.dealOut fuel = g
  | 0 => rfl
  | _ + 1 => by simp [Game.dealOut, idle]

private theorem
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

/-- What a choice menu offers: no deal, and nothing while a blind is owed. -/
private theorem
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
      | raise chips =>
        obtain ⟨size, -, rfl⟩ := List.mem_map.mp from_a
        cases size <;> simp [Edge.ofSize, Edge.isChance_eq, Edge.Shape.isChance]
      | blind chips => simp [Edge.ofAction?] at from_a
      | _ =>
        simp only [Edge.ofAction?, Option.toList_some, List.mem_singleton] at from_a
        subst from_a
        simp [Edge.isChance_eq, Edge.Shape.isChance]
    · simp [post, Edge.ofAction?] at mem

/-- Following a menu edge plays a legal action of the exact game. -/
theorem
  follow_legal
    (x   : Node r n)
    {e   : Edge}
    (mem : e ∈ x.menu)
  :
    ∃ a, x.game.Legal a ∧ (x.follow e).game = x.game.act a
  :=
    by
    unfold menu at mem
    change ∃ a, x.game.Legal a ∧ x.game.follow e = x.game.act a
    split at mem
    · simp at mem
    · rename_i stop
      simp only [Bool.not_eq_true] at stop
      split at mem
      · rename_i deal
        split at mem
        · rename_i allowed
          obtain rfl : e = .draw := by simpa using mem
          refine ⟨_, allowed, ?_⟩
          simp only [
            Game.follow,
            stop,
            Bool.false_eq_true,
            ↓reduceIte,
            Edge.isChance,
            deal
          ]
          rfl
        · simp at mem
      · rename_i deal
        simp only [Bool.not_eq_true] at deal
        simp only [info, Public.observe, Public.menu, Path.toList_ofList] at mem
        obtain ⟨chance, posted⟩ := mem_choices stop deal (List.mem_of_mem_drop mem)
        have choice : x.game.isChoice = true := by simp [Game.isChoice, stop, deal]
        obtain ⟨a, some, dealt, owed⟩ := actionize_some x.game chance
        refine ⟨_, Game.legal_snap choice posted a dealt owed, ?_⟩
        simp only [
          Game.follow,
          stop,
          chance,
          dealOut_idle x.game deal,
          Bool.false_eq_true,
          ↓reduceIte,
          some
        ]

theorem
  follow_before
    (x   : Node r n)
    {e   : Edge}
    (mem : e ∈ x.menu)
  :
    Game.Before (x.follow e).game x.game
  :=
    by
    obtain ⟨a, legal, eq⟩ := follow_legal x mem
    rw [eq]
    exact Game.act_before legal

/-- The bet-grid game terminates: from any node, every line through the menus is finite. -/
instance
  terminating
  :
    Terminating (Node r n)
  where
    wf :=
      Subrelation.wf (r := InvImage Game.order.rel fun x : Node r n => x.game.rank)
        (fun {_ x} ⟨m, eq⟩ => eq ▸ follow_before x m.property)
        (InvImage.wf _ Game.order.wf)

end Node
end Nlhe
