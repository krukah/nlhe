import Style

namespace Solver.Depth

/-- Where a hand is: in play, or at the horizon with the picks of the seats before `next`, or with them all. -/
inductive
  Phase
    (seats : Nat)
    (D     : Nat)
  where
  | play
  | pick (next : Fin seats) (made : Vector (Fin D) next)
  | priced (picks : Vector (Fin D) seats)

/-- One more pick, and the price is due once everyone has made one. -/
def
  Phase.push
    {seats : Nat}
    (next  : Fin seats)
    (made  : Vector (Fin D) next)
    (way   : Fin D)
  :
    Phase seats D
  :=
    if more : next + 1 < seats then
      .pick ⟨next + 1, more⟩ (made.push way)
    else
      .priced ((made.push way).cast (by omega))

end Solver.Depth
