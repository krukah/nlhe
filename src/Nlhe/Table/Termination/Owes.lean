import Nlhe.Least
import Nlhe.Table.Conservation
import Nlhe.Table.Conservation.Afford
import Nlhe.Cfr.Exact
import Nlhe.Table.Termination.Measure
import Nlhe.Table.Termination.Order
import Nlhe.Table.Termination.Seek

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- The round is open at a choice. -/
theorem
  not_alright
    {g      : Game n}
    (choice : g.isChoice = true)
  :
    g.isEveryoneAlright = false
  :=
    by
    cases alright : g.isEveryoneAlright with
    | false => rfl
    | true =>
      simp only [isChoice, mustStop, mustDeal, alright] at choice
      split at choice <;> simp_all

/-- The action reaches every seat. -/
theorem
  exists_seatAt
    (g : Game n)
    (i : Fin n)
  :
    ∃ k, g.seatAt (g.ticker + k) = g.seat i
  :=
    by
    obtain ⟨k, reaches⟩ := reach n (g.dealer.val + g.ticker) i i.isLt
    have idx : (g.dealer.val + (g.ticker + k)) % n = i := by rwa [← Nat.add_assoc]
    exact ⟨k, by simp only [seatAt, idx]⟩

/-- An unmatched table has a seat that owes, and the action reaches it. -/
theorem
  exists_owes
    (g         : Game n)
    (unmatched : g.isEveryoneMatched = false)
  :
    ∃ k, g.OwesAt (g.ticker + k)
  :=
    by
    simp only [isEveryoneMatched, List.all_eq_false, List.mem_filter] at unmatched
    obtain ⟨s, ⟨mem, betting⟩, owes⟩ := unmatched
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp mem
    obtain ⟨k, here⟩ := g.exists_seatAt ⟨i, by simpa using lt⟩
    refine ⟨k, ?_⟩
    rw [OwesAt, here]
    exact ⟨by simpa [seat] using betting, by simpa [seat] using owes⟩

/-- Past two rounds of the table, everyone has acted. -/
theorem
  touched_of_late
    {g    : Game n}
    (late : n + 2 < g.ticker)
  :
    g.isEveryoneTouched = true
  :=
    by
    simp only [isEveryoneTouched, decide_eq_true_eq]
    split <;> (try split) <;> omega

/-- A live table where everyone has acted is not matched. -/
theorem
  unmatched_of_late
    {g       : Game n}
    (live    : g.isEveryoneAlright = false)
    (touched : g.isEveryoneTouched = true)
  :
    g.isEveryoneMatched = false
  :=
    by
    cases matched : g.isEveryoneMatched with
    | false => rfl
    | true => simp [isEveryoneAlright, isEveryoneCalling, touched, matched] at live

/-- The seat that owes next is not the one acting now. -/
theorem
  gap_ne_zero
    (g       : Game n)
    (settled : ¬g.OwesAt g.ticker)
    (spec    : g.OwesAt (g.ticker + g.gap))
  :
    g.gap ≠ 0
  :=
    fun zero => settled (by simpa [zero] using spec)

/-- Passing the action moves the ticker forward, and past no betting seat. -/
theorem
  nextPlayer_spec
    {m    : Nat}
    (g    : Game (m + 1))
    (live : g.isEveryoneAlright = false)
  :
    ∃ t, 0 < t ∧ g.nextPlayer.ticker = g.ticker + t
      ∧ ∀ i, 0 < i → i < t → (g.seatAt (g.ticker + i)).state ≠ .betting
  :=
    by
    have next : g.nextPlayer = seek (m + 1) g := by simp [nextPlayer, live]
    rw [next]
    exact seek_spec m g

end Game
end Nlhe
