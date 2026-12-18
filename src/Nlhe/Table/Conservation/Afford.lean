import Nlhe.Table.Act
import Nlhe.Table.Act.Root

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- A legal action never commits more than the actor has behind. -/
theorem
  Legal.afford
    {g     : Game n}
    {a     : Action}
    (legal : g.Legal a)
  :
    a.chips ≤ g.actor.stack
  :=
    by
    cases a with
    | draw _ => exact Nat.zero_le _
    | fold => exact Nat.zero_le _
    | check => exact Nat.zero_le _
    | raise chips =>
      obtain ⟨-, -, under⟩ := legal_raise_iff.mp legal
      exact Nat.le_of_lt under
    | shove chips =>
      obtain ⟨-, -, -, rfl⟩ := legal_shove_iff.mp legal
      exact le_refl _
    | call chips =>
      obtain ⟨-, -, may, rfl⟩ := legal_call_iff.mp legal
      simp only [mayCall, Bool.and_eq_true, decide_eq_true_eq] at may
      have := may.2
      simp only [Action.chips, toShove] at *
      chips
    | blind chips =>
      obtain ⟨-, -, rfl⟩ := legal_blind_iff.mp legal
      simp only [Action.chips, toPost]
      split <;> exact Nat.min_le_right _ _

end Game
end Nlhe
