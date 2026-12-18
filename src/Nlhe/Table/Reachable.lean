import Nlhe.Table.Sound

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- Hands reached from `start` by legal play. -/
inductive
  Reachable
    (start : Game n)
  :
    Game n → Prop
  | refl : Reachable start start
  | act {g : Game n} {a : Action} : Reachable start g → g.Legal a → Reachable start (g.act a)

theorem
  Sound.reachable
    {start   : Game n}
    {g       : Game n}
    (sound   : start.Sound)
    (reach   : Reachable start g)
  :
    g.Sound
  :=
    by
    induction reach with
    | refl => exact sound
    | act _ legal ih => exact ih.act legal

/-- A sound hand's largest contribution belongs to a seat still in. -/
theorem
  Sound.covered
    {g     : Game n}
    (sound : g.Sound)
  :
    Showdown.Covered g.ledger.toList
  :=
    by
    rw [ledger, Vector.toList_map]
    obtain ⟨l, live, top⟩ := sound.fair.covered
    refine ⟨_, List.mem_map.mpr ⟨g.seat l, g.seat_mem l, rfl⟩, by simpa [Settlement.live, Settlement.ante] using live,
      fun q mem => ?_⟩
    obtain ⟨s, held, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp held
    exact top ⟨i, by simpa using lt⟩

end Game
end Nlhe
