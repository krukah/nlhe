import Nlhe.Table.Snap
import Nlhe.Table.Termination
import Nlhe.Table.Termination.Measure
import Nlhe.Table.Payout

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-! ### Seats under the transition's pieces -/

theorem
  seat_setActor
    (g : Game n)
    (f : Seat → Seat)
    (i : Fin n)
  :
    (g.setActor f).seat i = if i = g.actorIdx then f g.actor else g.seat i
  :=
    by
    simp only [seat, setActor, Vector.getElem_set]
    split <;> split <;> simp_all [Fin.ext_iff]

theorem
  actorIdx_setActor
    (g : Game n)
    (f : Seat → Seat)
  :
    (g.setActor f).actorIdx = g.actorIdx
  :=
    rfl

@[simp]
theorem
  actor_setActor
    (g : Game n)
    (f : Seat → Seat)
  :
    (g.setActor f).actor = f g.actor
  :=
    by
    simp [actor, seat_setActor, actorIdx_setActor]

@[simp]
theorem
  seat_addPot
    (g     : Game n)
    (chips : Chips)
    (i     : Fin n)
  :
    (g.addPot chips).seat i = g.seat i
  :=
    rfl

@[simp]
theorem
  actorIdx_addPot
    (g     : Game n)
    (chips : Chips)
  :
    (g.addPot chips).actorIdx = g.actorIdx
  :=
    rfl

@[simp]
theorem
  actor_addPot
    (g     : Game n)
    (chips : Chips)
  :
    (g.addPot chips).actor = g.actor
  :=
    rfl

end Game
end Nlhe
