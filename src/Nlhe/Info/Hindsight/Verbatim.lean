import Nlhe.Info.Hindsight.Myopic

namespace Nlhe

/-- Words of the full lookback's earlier edges heads-up: the engine's `HINDSIGHT_WORDS`. -/
def
  hindsightWords
  :
    Nat
  :=
    3 * 1 + 1

/-- The engine's `Verbatim`, the full lookback: the current street, and every earlier edge. -/
structure
  Verbatim
  where
    street  : Myopic
    earlier : Path hindsightWords
  deriving DecidableEq, Repr, Inhabited

namespace Verbatim

def
  «recall»
    (past : List Edge)
  :
    Verbatim
  :=
    ⟨Myopic.recall past, .ofList ((priorStreets past).take (Path.capacity hindsightWords)).reverse⟩

def
  words
    (v : Verbatim)
  :
    List UInt64
  :=
    v.street.words ++ v.earlier.words.toList

def
  unpack
    (words : List UInt64)
  :
    Verbatim
  :=
    ⟨Myopic.unpack words, .ofWords (takeWords hindsightWords (words.drop 1))⟩

theorem
  unpack_words
    (v : Verbatim)
  :
    unpack v.words = v
  :=
    by
    have one : v.street.words.length = 1 := by simp [Myopic.words]
    have earlier := takeWords_append v.earlier.words []
    rw [List.append_nil] at earlier
    simp only [
      unpack,
      words,
      Myopic.unpack_append,
      List.drop_left' one,
      earlier,
      Path.ofWords_words
    ]

instance
  :
    Hindsight Verbatim
  where
    «recall» _ _ := «recall»
    subgame v := v.street.subgame
    words        := words
    unpack       := unpack
    unpack_words := unpack_words

instance
  :
    ToString Verbatim
  :=
    ⟨fun v => s!"{v.street}@{v.earlier}"⟩

end Verbatim
end Nlhe
