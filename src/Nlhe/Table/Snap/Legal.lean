import Nlhe.Table.Snap

namespace Nlhe

namespace Game

variable
  {n : Nat}
  {g : Game n}

section Choice

variable
  (choice : g.isChoice = true)
  (posted : g.mustPost = false)
include choice posted

theorem
  legal_shove
    (may : g.mayShove = true)
  :
    g.Legal (.shove g.toShove)
  :=
    legal_shove_iff.mpr ⟨choice, posted, may, rfl⟩

theorem
  legal_call
    (may : g.mayCall = true)
  :
    g.Legal (.call g.toCall)
  :=
    legal_call_iff.mpr ⟨choice, posted, may, rfl⟩

theorem
  legal_check
    (may : g.mayCheck = true)
  :
    g.Legal .check
  :=
    legal_check_iff.mpr ⟨choice, posted, may⟩

theorem
  legal_fold
    (may : g.mayFold = true)
  :
    g.Legal .fold
  :=
    legal_fold_iff.mpr ⟨choice, posted, may⟩

theorem
  legal_passive
  :
    g.Legal g.passive
  :=
    by
    unfold passive
    split
    · exact legal_check choice posted (by assumption)
    · exact legal_fold choice posted (mayFold_of_mayCheck choice (Bool.eq_false_iff.mpr ‹_›))

theorem
  legal_snapShove
  :
    g.Legal g.snapShove
  :=
    by
    unfold snapShove
    split
    · exact legal_shove choice posted ‹_›
    · split
      · exact legal_call choice posted ‹_›
      · exact legal_passive choice posted

theorem
  legal_snapRaise
    (chips : Chips)
  :
    g.Legal (g.snapRaise chips)
  :=
    by
    unfold snapRaise
    split_ifs with unbound low
    · exact legal_snapShove choice posted
    all_goals
      have open_ : ¬g.toShove ≤ chips ∧ g.mayRaise = true := by simpa using unbound
      obtain ⟨below, may⟩ := open_
    · exact legal_raise_iff.mpr ⟨may, le_refl _, (mayRaise_iff.mp may).2⟩
    · exact legal_raise_iff.mpr ⟨may, by chips, by chips⟩

theorem
  legal_snapCall
  :
    g.Legal g.snapCall
  :=
    by
    unfold snapCall
    split
    · exact legal_call choice posted ‹_›
    · split
      · exact legal_shove choice posted ‹_›
      · exact legal_passive choice posted

theorem
  legal_snapCheck
  :
    g.Legal g.snapCheck
  :=
    by
    unfold snapCheck
    split
    · exact legal_check choice posted ‹_›
    · split
      · exact legal_call choice posted ‹_›
      · exact legal_fold choice posted (mayFold_of_mayCheck choice (Bool.eq_false_iff.mpr ‹_›))

theorem
  legal_snapFold
  :
    g.Legal g.snapFold
  :=
    by
    unfold snapFold
    split
    · exact legal_fold choice posted ‹_›
    · refine legal_check choice posted ?_
      have := g.stake_le_maxStake
      rename_i cannot
      have settled : ¬g.actor.stake < g.maxStake :=
        fun owes => cannot (mayFold_iff.mpr ⟨choice, toCall_pos_iff.mpr owes⟩)
      refine mayCheck_iff.mpr ⟨choice, ?_⟩
      chips

/-- The nearest legal action to any wager is legal. -/
theorem
  legal_snap
    (a     : Action)
    (dealt : ∀ cards, a ≠ .draw cards)
    (owed  : ∀ chips, a ≠ .blind chips)
  :
    g.Legal (g.snap a)
  :=
    by
    cases a with
    | draw cards  => exact absurd rfl (dealt cards)
    | blind chips => exact absurd rfl (owed chips)
    | raise chips => exact legal_snapRaise choice posted chips
    | shove _     => exact legal_snapShove choice posted
    | call _      => exact legal_snapCall choice posted
    | check       => exact legal_snapCheck choice posted
    | fold        => exact legal_snapFold choice posted

end Choice

end Game
end Nlhe
