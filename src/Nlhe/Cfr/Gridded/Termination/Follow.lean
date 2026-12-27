import Nlhe.Cfr.Gridded.Termination

namespace Nlhe

namespace Node

variable
  {r : Regime}
  {n : Nat}

/-- At a deal, the menu's one edge deals the runout, a legal draw. -/
private theorem
  follow_legal_draw
    (g       : Game n)
    (stop    : g.mustStop ≠ true)
    (deal    : g.mustDeal = true)
    (allowed : g.isAllowed (.draw g.runout) = true)
  :
    ∃ a, g.Legal a ∧ g.follow .draw = g.act a
  :=
    by
    simp only [ne_eq, Bool.not_eq_true] at stop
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

/-- At a choice, a menu edge snaps to a legal action. -/
private theorem
  follow_legal_choice
    (x    : Node r n)
    {e    : Edge}
    (stop : x.game.mustStop ≠ true)
    (deal : x.game.mustDeal ≠ true)
    (mem  : e ∈ x.info.menu)
  :
    ∃ a, x.game.Legal a ∧ x.game.follow e = x.game.act a
  :=
    by
    simp only [ne_eq, Bool.not_eq_true] at stop deal
    simp only [info, Public.observe, Public.menu, Path.toList_ofList] at mem
    obtain ⟨chance, posted⟩ := mem_choices stop deal (List.mem_of_mem_drop mem)
    obtain ⟨a, some, dealt, owed⟩ := actionize_some x.game chance
    refine ⟨_, Game.legal_snap (Game.isChoice_iff.mpr ⟨stop, deal⟩) posted a dealt owed, ?_⟩
    simp only [
      Game.follow,
      stop,
      chance,
      dealOut_idle x.game deal,
      Bool.false_eq_true,
      ↓reduceIte,
      some
    ]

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
    split_ifs at mem with stop deal allowed
    · simp at mem
    · obtain rfl : e = .draw := by simpa using mem
      exact follow_legal_draw x.game stop deal allowed
    · simp at mem
    · exact follow_legal_choice x stop deal mem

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
