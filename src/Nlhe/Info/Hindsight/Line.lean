import Nlhe.Betting.Edge
import Nlhe.Betting.Edge.Action
import Nlhe.Betting.Edge.Kind

namespace Nlhe

/-- The engine's `Line`: one earlier street read nearest edge first, keeping its length, how
many edges raised, and how far back the latest raise was. -/
structure
  Line
  where
    length : Nat := 0
    raises : Nat := 0
    latest : Option Nat := none
  deriving DecidableEq, Repr, Inhabited

namespace Line

def
  push
    (l : Line)
    (e : Edge)
  :
    Line
  where
    length := l.length + 1
    raises := l.raises + if e.isAggro then 1 else 0
    latest := l.latest.or (if e.isAggro then some l.length else none)

/-- Raises, capped at two. -/
def
  cappedRaises
    (l : Line)
  :
    Nat
  :=
    min l.raises 2

/-- Who raised last, as a position on the street at a table of `n`; none when nobody raised. -/
def
  raiser
    (n : Nat)
    (l : Line)
  :
    Option (Fin n)
  :=
    l.latest.bind fun latest => if h : 0 < n then some ⟨(l.length - 1 - latest) % n, Nat.mod_lt _ h⟩ else none

/-- Raises in the low two bits, the raiser above counted from one, zero for nobody: the engine's
byte. -/
def
  byte
    (n : Nat)
    (l : Line)
  :
    Nat
  :=
    l.cappedRaises ||| ((l.raiser n).map (·.val + 1)).getD 0 <<< 2

end Line
end Nlhe
