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
    have differ : g.maxStake ≠ g.actor.stake :=
      fun same => Bool.eq_false_iff.mp cannot (mayCheck_iff.mpr ⟨choice, same⟩)
    refine mayFold_iff.mpr ⟨choice, toCall_pos_iff.mpr ?_⟩
    chips

end Game
end Nlhe
