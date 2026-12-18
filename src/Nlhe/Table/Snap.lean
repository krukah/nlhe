import Nlhe.Table.Abstraction

/-! `snap` lands on a legal action wherever a seat decides and no blind is owed. -/

namespace Nlhe
namespace Game

variable
  {n : Nat}
  {g : Game n}

theorem
  le_foldl_max
  :
    ∀ (l : List Nat) (a : Nat), a ≤ l.foldl max a
  | [], _ => Nat.le_refl _
  | y :: l, a => Nat.le_trans (Nat.le_max_left a y) (le_foldl_max l (max a y))

theorem
  mem_le_foldl_max
  :
    ∀ {l : List Nat} {x : Nat} (a : Nat), x ∈ l → x ≤ l.foldl max a
  | y :: l, x, a, mem => by
    rcases List.mem_cons.mp mem with rfl | rest
    · exact Nat.le_trans (Nat.le_max_right a x) (le_foldl_max l _)
    · exact mem_le_foldl_max (l := l) _ rest

/-- No seat is in for more than the top stake. -/
theorem
  seat_stake_le_maxStake
    (g : Game n)
    (i : Fin n)
  :
    (g.seat i).stake ≤ g.maxStake
  :=
    mem_le_foldl_max 0 (List.mem_map.mpr ⟨g.seat i, by simp [seat], rfl⟩)

theorem
  stake_le_maxStake
    (g : Game n)
  :
    g.actor.stake ≤ g.maxStake
  :=
    g.seat_stake_le_maxStake _

/-- A seat that may not check owes chips, so it may fold. -/
theorem
  mayFold_of_mayCheck
    (choice : g.isChoice = true)
    (cannot : g.mayCheck = false)
  :
    g.mayFold = true
  :=
    by
    have := g.stake_le_maxStake
    simp only [
      mayCheck,
      choice,
      Bool.true_and,
      beq_eq_false_iff_ne,
      ne_eq
    ] at cannot
    simp only [mayFold, choice, Bool.true_and, toCall]
    exact decide_eq_true (by chips)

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
    by
    simp [
      Legal,
      isAllowed,
      choice,
      posted,
      may
    ]

theorem
  legal_call
    (may : g.mayCall = true)
  :
    g.Legal (.call g.toCall)
  :=
    by
    simp [
      Legal,
      isAllowed,
      choice,
      posted,
      may
    ]

theorem
  legal_check
    (may : g.mayCheck = true)
  :
    g.Legal .check
  :=
    by
    simp [
      Legal,
      isAllowed,
      choice,
      posted,
      may
    ]

theorem
  legal_fold
    (may : g.mayFold = true)
  :
    g.Legal .fold
  :=
    by
    simp [
      Legal,
      isAllowed,
      choice,
      posted,
      may
    ]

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
    split
    · exact legal_snapShove choice posted
    · rename_i unbound
      simp only [
        Bool.or_eq_true,
        decide_eq_true_eq,
        Bool.not_eq_true',
        not_or,
        Bool.not_eq_false
      ] at unbound
      have bound := unbound.2
      simp only [mayRaise, choice, Bool.true_and, decide_eq_true_eq] at bound
      split
      · simp [Legal, isAllowed, unbound.2, bound]
      · simp only [
          Legal,
          isAllowed,
          unbound.2,
          Bool.true_and,
          Bool.and_eq_true,
          decide_eq_true_eq
        ]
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
    | draw cards => exact absurd rfl (dealt cards)
    | blind chips => exact absurd rfl (owed chips)
    | raise chips => exact legal_snapRaise choice posted chips
    | shove _ => exact legal_snapShove choice posted
    | call _ =>
      dsimp only [snap]
      split
      · exact legal_call choice posted ‹_›
      · split
        · exact legal_shove choice posted ‹_›
        · exact legal_passive choice posted
    | check =>
      dsimp only [snap]
      split
      · exact legal_check choice posted ‹_›
      · split
        · exact legal_call choice posted ‹_›
        · exact legal_fold choice posted (mayFold_of_mayCheck choice (Bool.eq_false_iff.mpr ‹_›))
    | fold =>
      dsimp only [snap]
      split
      · exact legal_fold choice posted ‹_›
      · refine legal_check choice posted ?_
        have := g.stake_le_maxStake
        rename_i cannot
        have owes : ¬g.maxStake - g.actor.stake > 0 := by simpa [mayFold, choice, toCall] using cannot
        simp only [mayCheck, choice, Bool.true_and, beq_iff_eq]
        chips

end Choice

end Game
end Nlhe
