import Nlhe.Table.Abstraction

namespace Nlhe.Game

variable
  {n : Nat}

/-- This state as training would hold it, had the raise out of `before` been its on-tree edge: the menus that
follow a size off the grid are not ones a blueprint has seen. Itself when the two disagree on who acts. -/
def
  retold
    (g      : Game n)
    (before : Game n)
    (e      : Edge)
  :
    Game n
  :=
    if e.isAggro then
      match before.actionize e with
      | some a =>
        let told := before.act (before.snap a)
        if told.turn = g.turn then told else g
      | none => g
    else
      g

/-- What an edge means here, chosen as if this were `told`. The answer to an all-in is itself all-in, so where
the bet was only told as one, that answer is a call. -/
def
  reply
    (g    : Game n)
    (told : Game n)
    (e    : Edge)
  :
    Edge
  :=
    if e.isShove && g.mayCall && !told.mayCall then .call else e

end Nlhe.Game
