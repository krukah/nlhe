import Nlhe.Least
import Nlhe.Table.Conservation
import Nlhe.Cfr.Exact
import Nlhe.Table.Termination.Measure

namespace Nlhe

namespace Game

variable
  {n : Nat}

theorem
  setActor_tally
    (g : Game n)
    (f : Seat → Seat)
    (φ : Seat → Nat)
  :
    (g.setActor f).tally φ + φ g.actor = g.tally φ + φ (f g.actor)
  :=
    by
    have := sum_set (g.seats.toList.map φ) g.actorIdx.val (by simp) (φ (f g.actor))
    simpa [
      setActor,
      tally,
      actor,
      seat,
      Vector.toList_set,
      List.map_set
    ] using this

/-- Rewriting the actor to itself changes nothing. -/
theorem
  setActor_id
    (g    : Game n)
    (f    : Seat → Seat)
    (same : f g.actor = g.actor)
  :
    g.setActor f = g
  :=
    by
    unfold setActor
    rw [same]
    change ({ g with seats := g.seats.set g.actorIdx.val (g.seats[g.actorIdx.val]'g.actorIdx.isLt) g.actorIdx.isLt } :
        Game n) = g
    rw [Vector.set_getElem_self]

theorem
  seek_board
    (fuel : Nat)
    (g    : Game n)
  :
    (seek fuel g).board = g.board
  :=
    by
    rw [seek_eq_ticker]

theorem
  seek_dealer
    (fuel : Nat)
    (g    : Game n)
  :
    (seek fuel g).dealer = g.dealer
  :=
    by
    rw [seek_eq_ticker]

theorem
  nextPlayer_seats
    (g : Game n)
  :
    g.nextPlayer.seats = g.seats
  :=
    by
    unfold nextPlayer
    split <;> simp [seek_seats]

theorem
  nextPlayer_pot
    (g : Game n)
  :
    g.nextPlayer.pot = g.pot
  :=
    by
    unfold nextPlayer
    split <;> simp [seek_pot]

theorem
  nextPlayer_board
    (g : Game n)
  :
    g.nextPlayer.board = g.board
  :=
    by
    unfold nextPlayer
    split <;> simp [seek_board]

theorem
  nextPlayer_dealer
    (g : Game n)
  :
    g.nextPlayer.dealer = g.dealer
  :=
    by
    unfold nextPlayer
    split <;> simp [seek_dealer]

/-- An idle seat and a clear stretch after it make a clear stretch one longer. -/
theorem
  clear_succ
    (g     : Game n)
    {t     : Nat}
    (idle  : (g.seatAt (g.ticker + 1)).state ≠ .betting)
    (clear : ∀ i, 0 < i → i < t → (g.seatAt (g.ticker + 1 + i)).state ≠ .betting)
  :
    ∀ i, 0 < i → i < t + 1 → (g.seatAt (g.ticker + i)).state ≠ .betting
  :=
    by
    intro i pos within
    by_cases one : i = 1
    · subst one
      exact idle
    · have := clear (i - 1) (by omega) (by omega)
      rwa [show g.ticker + 1 + (i - 1) = g.ticker + i by omega] at this

/-- The ticker moves forward, and past no betting seat. -/
theorem
  seek_spec
  :
    ∀ (fuel : Nat) (g : Game n),
      ∃ t, 0 < t ∧ (seek (fuel + 1) g).ticker = g.ticker + t
        ∧ ∀ i, 0 < i → i < t → (g.seatAt (g.ticker + i)).state ≠ .betting
  | 0, g => by
    refine ⟨1, Nat.one_pos, ?_, fun _ pos within => absurd within (Nat.not_lt_of_le pos)⟩
    rw [seek]
    split <;> rfl
  | fuel + 1, g => by
    rw [seek]
    split
    · exact ⟨1, Nat.one_pos, rfl, fun _ pos within => absurd within (Nat.not_lt_of_le pos)⟩
    · next idle =>
      obtain ⟨t, pos, tick, clear⟩ := seek_spec fuel { g with ticker := g.ticker + 1 }
      refine ⟨t + 1, Nat.succ_pos t, ?_, clear_succ g idle clear⟩
      rw [tick]
      change g.ticker + 1 + t = _
      omega

end Game
end Nlhe
