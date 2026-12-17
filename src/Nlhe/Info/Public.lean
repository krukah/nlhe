import Nlhe.Info.Field
import Nlhe.Info.Hindsight.Myopic
import Nlhe.Table.Abstraction

namespace Nlhe

/-- The public half of an info set at a table of `n`: the engine's `NlhePublic<H>`, the betting
remembered under lookback `H`, the edges on offer, and the field. -/
structure
  Public
    (n : Nat)
    (H : Type := Myopic)
  where
    hindsight : H
    choices   : Path
    field     : Field n
  deriving DecidableEq

namespace Public

variable
  {n : Nat}
  {H : Type}
  [Hindsight H]

/-- The engine's `NlhePublic::at`: the public half at `g`, given the path's edges nearest
first. -/
def
  observe
    (r    : Regime)
    (g    : Game n)
    (past : List Edge)
  :
    Public n H
  :=
    let hindsight : H := Hindsight.recall n g.banked past
    ⟨hindsight, .ofList (g.choices r (Hindsight.subgame hindsight).aggression), g.field⟩

def
  subgame
    (p : Public n H)
  :
    Subgame
  :=
    Hindsight.subgame p.hindsight

def
  aggression
    (p : Public n H)
  :
    Nat
  :=
    p.subgame.aggression

def
  menu
    (p : Public n H)
  :
    List Edge
  :=
    p.choices.toList

/-- The public key: the hindsight's words, the choices', the field's. -/
def
  key
    (p : Public n H)
  :
    List UInt64
  :=
    Hindsight.words p.hindsight ++ p.choices.words.toList ++ [p.field.toInt32.toUInt32.toUInt64]

end Public
end Nlhe
