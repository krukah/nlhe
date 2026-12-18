import Nlhe.Table.Game.Seats
import Nlhe.Table.Game.Seats.Next

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-! ### The invariant -/

/-- What the seats of a hand in legal play satisfy. -/
structure
  Fair
    (g : Game n)
  :
    Prop
  where
    stake_le : ∀ i, (g.seat i).stake ≤ (g.seat i).spent
    prior_le : ∀ i j, ((g.seat j).state = .betting ∨ 0 < (g.seat j).stake) →
      (g.seat i).spent - (g.seat i).stake ≤ (g.seat j).spent - (g.seat j).stake
    folded   : ∀ i, (g.seat i).state = .folding → (g.seat i).stake = 0 ∨ (g.seat i).stake < g.maxStake
    covered  : ∃ l, (g.seat l).state ≠ .folding ∧ ∀ i, (g.seat i).spent ≤ (g.seat l).spent

theorem
  Fair.congr
    {g'   : Game n}
    {g    : Game n}
    (fair : g.Fair)
    (same : ∀ i, g'.seat i = g.seat i)
  :
    g'.Fair
  :=
    by
    have stakes := maxStake_congr fun i => congrArg Seat.stake (same i)
    exact ⟨fun i => same i ▸ fair.stake_le i, fun i j => same i ▸ same j ▸ fair.prior_le i j,
      fun i => same i ▸ stakes ▸ fair.folded i, let ⟨l, live, top⟩ := fair.covered; ⟨l, same l ▸ live,
        fun i => same i ▸ same l ▸ top i⟩⟩

theorem
  seat_nextPlayer
    (g : Game n)
    (i : Fin n)
  :
    g.nextPlayer.seat i = g.seat i
  :=
    by
    simp [seat, nextPlayer_seats]

end Game
end Nlhe
