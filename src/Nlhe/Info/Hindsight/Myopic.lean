import Nlhe.Info.Hindsight.Hindsight

namespace Nlhe

/-- The engine's `Myopic`, the street lookback: the current street's edges and nothing before
them. -/
structure
  Myopic
  where
    subgame : Subgame
  deriving DecidableEq, Repr, Inhabited

namespace Myopic

/-- Reads the street off a history given nearest edge first, keeping its nearest edges that
fit. -/
def
  «recall»
    (past : List Edge)
  :
    Myopic
  :=
    ⟨.ofList ((past.takeWhile Edge.isChoice).take (Path.capacity 1)).reverse⟩

def
  words
    (m : Myopic)
  :
    List UInt64
  :=
    m.subgame.words.toList

def
  unpack
    (words : List UInt64)
  :
    Myopic
  :=
    ⟨.ofWords (takeWords 1 words)⟩

theorem
  unpack_append
    (m    : Myopic)
    (rest : List UInt64)
  :
    unpack (m.words ++ rest) = m
  :=
    by
    simp [unpack, words, takeWords_append, Path.ofWords_words]

instance
  :
    Hindsight Myopic
  where
    «recall» _ _ := «recall»
    subgame := subgame
    words   := words
    unpack  := unpack
    unpack_words m := by simpa using unpack_append m []

instance
  :
    ToString Myopic
  :=
    ⟨fun m => toString m.subgame⟩

end Myopic
end Nlhe
