import Nlhe.Info.Path
import Nlhe.Table.Abstraction

namespace Nlhe

/-- What an info set keeps of the betting under the street lookback: the current street's edges
and nothing before them. -/
structure Myopic where
  subgame : Path
  deriving DecidableEq, Repr, Inhabited

/-- Reads the street off a history given nearest edge first, keeping its nearest `capacity`
edges. -/
def Myopic.recall (past : List Edge) (capacity : Nat := maxPathEdges) : Myopic :=
  ⟨((past.takeWhile Edge.isChoice).take capacity).reverse⟩

/-- The public half of an info set: the betting remembered and the edges on offer. -/
structure Public where
  hindsight : Myopic
  choices : Path
  deriving DecidableEq, Repr, Inhabited

namespace Public

/-- The public half at `g`, given the path's edges nearest first. -/
def observe {n : Nat} (r : Regime) (g : Game n) (past : List Edge) : Public :=
  let hindsight := Myopic.recall past
  ⟨hindsight, g.choices r (Path.aggression hindsight.subgame)⟩

def menu (p : Public) : List Edge := p.choices

/-- One number per public key, injective while the street fits a word. -/
def key (p : Public) : Nat := Path.pack p.hindsight.subgame + 2 ^ 60 * Path.pack p.choices

end Public
end Nlhe
