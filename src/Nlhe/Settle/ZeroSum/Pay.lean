import Nlhe.Settle.ZeroSum

namespace Nlhe

namespace Showdown

theorem
  pay_length
    (s       : Showdown)
    (share   : Chips)
    (bonus   : Nat)
    (seats   : List Settlement)
    (rewards : List Chips)
  :
    (s.pay share bonus seats rewards).length = rewards.length
  :=
    by
    induction seats generalizing bonus rewards with
    | nil => cases rewards <;> simp [pay]
    | cons p rest ih =>
      cases rewards with
      | nil => simp [pay]
      | cons r rs =>
        simp only [pay]
        split <;> simp [ih]

/-- A payment adds one share per winner and one odd chip to each of the first `bonus`. -/
theorem
  pay_sum
    (s       : Showdown)
    (share   : Chips)
    (bonus   : Nat)
    (seats   : List Settlement)
    (rewards : List Chips)
    (len     : rewards.length = seats.length)
  :
    (s.pay share bonus seats rewards).sum
      = rewards.sum + share * (seats.filter s.wins).length + min bonus (seats.filter s.wins).length
  :=
    by
    induction seats generalizing bonus rewards with
    | nil => cases rewards <;> simp_all [pay]
    | cons p rest ih =>
      cases rewards with
      | nil => simp at len
      | cons r rs =>
        have len' : rs.length = rest.length := by simpa using len
        cases won : s.wins p with
        | true =>
          have := ih (bonus - 1) rs len'
          simp only [
            pay,
            won,
            ↓reduceIte,
            List.sum_cons,
            List.filter_cons_of_pos won,
            List.length_cons,
            Nat.mul_succ,
            this
          ]
          by_cases odd : bonus > 0 <;> simp only [odd, ↓reduceIte] <;> chips
        | false =>
          have := ih bonus rs len'
          have skip : (p :: rest).filter s.wins = rest.filter s.wins := List.filter_cons_of_neg (by simp [won])
          simp only [
            pay,
            won,
            Bool.false_eq_true,
            ↓reduceIte,
            List.sum_cons,
            skip,
            this
          ]
          chips

theorem
  distribute_ledger
    (s : Showdown)
  :
    s.distribute.ledger = s.ledger
  :=
    by
    unfold distribute
    dsimp only
    split <;> rfl

theorem
  distribute_best
    (s : Showdown)
  :
    s.distribute.best = s.best
  :=
    by
    unfold distribute
    dsimp only
    split <;> rfl

theorem
  distribute_distributing
    (s : Showdown)
  :
    s.distribute.distributing = s.distributing
  :=
    by
    unfold distribute
    dsimp only
    split <;> rfl

/-- A distribution with a winner pays out exactly the winnings. -/
theorem
  distribute_sum
    (s      : Showdown)
    (len    : s.rewards.length = s.ledger.length)
    (winner : (s.ledger.filter s.wins).length ≠ 0)
  :
    s.distribute.rewards.sum = s.rewards.sum + s.winnings ∧ s.distribute.rewards.length = s.ledger.length
  :=
    by
    unfold distribute
    simp only [winner, ↓reduceIte]
    refine ⟨?_, by
      rw [pay_length]
      exact len⟩
    rw [pay_sum _ _ _ _ _ len, Nat.min_eq_left (Nat.le_of_lt (Nat.mod_lt _ (Nat.pos_of_ne_zero winner)))]
    have := Nat.div_add_mod s.winnings (s.ledger.filter s.wins).length
    rw [Nat.mul_comm] at this
    chips

end Showdown
end Nlhe
