import Nlhe.Info.Path
import Nlhe.Info.Path.Push
import Nlhe.Info.Subgame
import Nlhe.Info.Pack
import Nlhe.Units

namespace Nlhe

/-- The engine's `Hindsight`: what an info set keeps of the betting before now. `recall` reads a
history given nearest edge first, with the chips banked from earlier streets, at a table of `n`.
A lookback packs into words and reads back from them. -/
class
  Hindsight
    (H : Type)
  where
    «recall»             : Nat → Chips → List Edge → H
    subgame              : H → Subgame
    words                : H → List UInt64
    unpack               : List UInt64 → H
    unpack_words (h : H) : unpack (words h) = h

/-- The engine's `by_ref` hand-off: what a history holds before its current street, once the
street and the deal that opened it are read off. -/
def
  priorStreets
    (past : List Edge)
  :
    List Edge
  :=
    (past.dropWhile Edge.isChoice).drop 1

/-- The first `w` words of a stream, zero past its end. -/
def
  takeWords
    (w     : Nat)
    (words : List UInt64)
  :
    Vector UInt64 w
  :=
    Vector.ofFn fun i => words.getD i.val 0

theorem
  takeWords_append
    {w    : Nat}
    (v    : Vector UInt64 w)
    (rest : List UInt64)
  :
    takeWords w (v.toList ++ rest) = v
  :=
    by
    ext i lt
    have short : i < v.toList.length := by simpa using lt
    simp only [takeWords, Vector.getElem_ofFn, List.getD_eq_getElem?_getD, List.getElem?_append_left short]
    simp [lt]

end Nlhe
