import Nlhe.Info.Path
import Nlhe.Table.Abstraction

namespace Nlhe

/-- What an info set keeps of the betting under the street lookback: the current street's edges
and nothing before them. -/
structure Myopic where
  subgame : Subgame
  deriving DecidableEq, Repr, Inhabited

/-- Reads the street off a history given nearest edge first, keeping its nearest edges that
fit. -/
def Myopic.recall (past : List Edge) : Myopic :=
  ⟨.ofList ((past.takeWhile Edge.isChoice).take (Path.capacity 1)).reverse⟩

/-- The public half of an info set: the betting remembered and the edges on offer. -/
structure Public where
  hindsight : Myopic
  choices : Path
  deriving DecidableEq, Repr, Inhabited

namespace Public

/-- The public half at `g`, given the path's edges nearest first. -/
def observe {n : Nat} (r : Regime) (g : Game n) (past : List Edge) : Public :=
  let hindsight := Myopic.recall past
  ⟨hindsight, .ofList (g.choices r hindsight.subgame.aggression)⟩

def menu (p : Public) : List Edge := p.choices.toList

/-- One number per public key: the two words side by side. -/
def key (p : Public) : Nat := p.hindsight.subgame.words[0].toNat + 2 ^ 64 * p.choices.words[0].toNat

end Public
end Nlhe
