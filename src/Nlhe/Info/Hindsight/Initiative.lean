import Nlhe.Info.Hindsight.Gist

namespace Nlhe

/-- The engine's `Initiative`: a `Gist` of the street just before this one alone. -/
structure
  Initiative
  where
    gist : Gist
  deriving DecidableEq, Repr, Inhabited

namespace Initiative

def
  «recall»
    (n      : Nat)
    (banked : Chips)
    (past   : List Edge)
  :
    Initiative
  :=
    ⟨Gist.summarize n (Myopic.recall past) banked ((priorStreets past).takeWhile Edge.isChoice)⟩

instance
  :
    Hindsight Initiative
  where
    «recall» := «recall»
    subgame i := i.gist.street.subgame
    words i := i.gist.words
    unpack words := ⟨Gist.unpack words⟩
    unpack_words i := by rw [Gist.unpack_words]

instance
  :
    ToString Initiative
  :=
    ⟨fun i => toString i.gist⟩

end Initiative
end Nlhe
