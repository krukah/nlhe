import Nlhe.Table.Conservation
import Nlhe.Table.Conservation.Afford

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- Chip conservation: no legal action creates or destroys a chip. Every chip in play at the
root is in play at every state below it. -/
theorem
  act_total
    {g     : Game n}
    {a     : Action}
    (legal : g.Legal a)
  :
    (g.act a).total = g.total
  :=
    by
    have afford := legal.afford
    cases a with
    | check => exact nextPlayer_total g
    | fold => exact (nextPlayer_total _).trans (fold_total g)
    | call chips => exact (nextPlayer_total _).trans (bet_total g chips afford)
    | blind chips => exact (nextPlayer_total _).trans (bet_total g chips afford)
    | raise chips => exact (nextPlayer_total _).trans (bet_total g chips afford)
    | shove chips => exact (nextPlayer_total _).trans (bet_total g chips afford)
    | draw cards =>
      simp only [act]
      split
      · rfl
      · exact (nextStreet_total _).trans (nextPlayer_total _)

theorem
  apply_total
    (g     : Game n)
    (a     : Action)
    (legal : g.Legal a)
  :
    (g.apply a legal).total = g.total
  :=
    act_total legal

end Game
end Nlhe
