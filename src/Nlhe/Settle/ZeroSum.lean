import Nlhe.Settle.Showdown

/-! The showdown pays out exactly what went in.

After each level the rewards total the ledger capped at that level, `Σ min(risked, level)`. The
levels rise until they pass every live seat's contribution. So the rewards total everything
risked, provided no folded seat put in more than every seat still in. -/

namespace Nlhe

theorem
  countP_lt
    {α   : Type}
    {p   : α → Bool}
    {q   : α → Bool}
    {l   : List α}
    (imp : ∀ x ∈ l, p x = true → q x = true)
    {x   : α}
    (mem : x ∈ l)
    (yes : q x = true)
    (no  : p x = false)
  :
    l.countP p < l.countP q
  :=
    by
    induction l with
    | nil => cases mem
    | cons a rest ih =>
      have mono : rest.countP p ≤ rest.countP q :=
        List.countP_mono_left fun y held => imp y (List.mem_cons_of_mem _ held)
      rw [List.countP_cons, List.countP_cons]
      rcases List.mem_cons.mp mem with rfl | tail
      · simp only [yes, no, ↓reduceIte, Bool.false_eq_true]
        omega
      · have := ih (fun y held => imp y (List.mem_cons_of_mem _ held)) tail
        have head := imp a List.mem_cons_self
        cases pa : p a <;> cases qa : q a <;> simp_all
        omega

namespace Showdown

/-- The ledger capped at a level: what every seat put in up to it. -/
def
  capped
    (ledger : List Settlement)
    (level  : Chips)
  :
    Chips
  :=
    (ledger.map fun p => min p.pnl.risked level).sum

/-- Everything risked. -/
def
  risked
    (ledger : List Settlement)
  :
    Chips
  :=
    (ledger.map (·.pnl.risked)).sum

/-- The largest contribution belongs to a hand still in: no folded seat put in more than every
live one. Without it the excess has no claimant. -/
def
  Covered
    (ledger : List Settlement)
  :
    Prop
  :=
    ∃ p ∈ ledger, p.live = true ∧ ∀ q ∈ ledger, q.pnl.risked ≤ p.pnl.risked

/-- Rewards total the ledger capped at the level paid, seat for seat. -/
def
  Inv
    (s : Showdown)
  :
    Prop
  :=
    s.rewards.sum = capped s.ledger s.distributing ∧ s.rewards.length = s.ledger.length

/-- Seats with chips above the level paid. -/
def
  owed
    (s : Showdown)
  :
    Nat
  :=
    s.ledger.countP fun p => decide (p.pnl.risked > s.distributing)

/-- Every live seat outside the tiers still to come is paid up. -/
def
  Served
    (s : Showdown)
  :
    Prop
  :=
    ∀ p ∈ s.ledger, p.live = true → s.candidate p = false → p.pnl.risked ≤ s.distributing

end Showdown
end Nlhe
