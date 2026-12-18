import Nlhe.Least
import Nlhe.Table.Conservation
import Nlhe.Cfr.Exact

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- A per-seat quantity, summed over the table. -/
def
  tally
    (g : Game n)
    (φ : Seat → Nat)
  :
    Nat
  :=
    (g.seats.toList.map φ).sum

/-- Seats in a given state. -/
def
  census
    (g     : Game n)
    (state : State)
  :
    Nat
  :=
    g.tally fun s => if s.state = state then 1 else 0

def
  streetsLeft
    (g : Game n)
  :
    Nat
  :=
    3 - g.street.toNat

/-- Seats in the state a chipless action can still leave: folded while a blind is owed, all-in
after. -/
def
  posture
    (g : Game n)
  :
    Nat
  :=
    if g.mustPost then g.census .folding else g.census .shoving

/-- The seat the action reaches at tick `t`. -/
def
  seatAt
    (g : Game n)
    (t : Nat)
  :
    Seat
  :=
    g.seat ⟨(g.dealer.val + t) % n, Nat.mod_lt _ g.dealer.pos⟩

/-- The seat at tick `t` is betting and owes chips. -/
def
  OwesAt
    (g : Game n)
    (t : Nat)
  :
    Prop
  :=
    (g.seatAt t).state = .betting ∧ (g.seatAt t).stake ≠ g.maxStake

/-- Ticks until the action reaches a seat that owes chips. -/
noncomputable def
  gap
    (g : Game n)
  :
    Nat
  :=
    least fun k => g.OwesAt (g.ticker + k)

noncomputable def
  rank
    (g : Game n)
  :
    Nat × Nat × Nat × Nat × Nat × Nat
  :=
    (g.streetsLeft, g.behind, g.census .betting, g.posture, n + 3 - g.ticker, g.gap)

@[instance_reducible]
def
  order
  :
    WellFoundedRelation (Nat × Nat × Nat × Nat × Nat × Nat)
  :=
    Prod.lex Nat.lt_wfRel
      (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))))

/-- `g'` ranks strictly below `g`. -/
def
  Before
    (g' : Game n)
    (g  : Game n)
  :
    Prop
  :=
    order.rel g'.rank g.rank

end Game
end Nlhe
