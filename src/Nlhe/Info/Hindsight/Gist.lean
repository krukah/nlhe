import Nlhe.Info.Hindsight.Myopic
import Nlhe.Info.Hindsight.Line

namespace Nlhe

/-- The engine's `Gist`, the summary lookback: the current street, and one word holding the pot
at the street's start and a byte per earlier street, nearest first. -/
structure
  Gist
  where
    street : Myopic
    lines  : UInt32
  deriving DecidableEq, Repr, Inhabited

namespace Gist

/-- The banked pot's bit length. -/
def
  pot
    (banked : Chips)
  :
    Nat
  :=
    if banked = 0 then 0 else banked.log2 + 1

/-- One byte per earlier street above the pot's byte, given the earlier edges nearest first. -/
def
  summarize
    (n       : Nat)
    (street  : Myopic)
    (banked  : Chips)
    (earlier : List Edge)
  :
    Gist
  where
    street := street
    lines  :=
      let step := fun (acc : Nat × Nat × Line) (e : Edge) =>
        let (word, shift, line) := acc
        if e.isChance then (word ||| line.byte n <<< shift, shift + 8, default) else (word, shift, line.push e)
      ((earlier ++ [Edge.draw]).foldl step (pot banked, 8, default)).1.toUInt32

/-- The `i`-th byte of the summary word. -/
def
  byte
    (g : Gist)
    (i : Nat)
  :
    UInt8
  :=
    (g.lines >>> (8 * i).toUInt32).toUInt8

def
  «recall»
    (n      : Nat)
    (banked : Chips)
    (past   : List Edge)
  :
    Gist
  :=
    summarize n (Myopic.recall past) banked (priorStreets past)

def
  words
    (g : Gist)
  :
    List UInt64
  :=
    g.street.words ++ [g.lines.toUInt64]

def
  unpack
    (words : List UInt64)
  :
    Gist
  :=
    ⟨Myopic.unpack words, (words.getD 1 0).toUInt32⟩

theorem
  unpack_words
    (g : Gist)
  :
    unpack g.words = g
  :=
    by
    have : g.street.words.length = 1 := by simp [Myopic.words]
    simp only [unpack, words, Myopic.unpack_append]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), this]
    have lines : g.lines.toUInt64.toUInt32 = g.lines := UInt32.toNat_inj.mp (by simp)
    simp [lines]

instance
  :
    Hindsight Gist
  where
    «recall»     := «recall»
    subgame g := g.street.subgame
    words        := words
    unpack       := unpack
    unpack_words := unpack_words

instance
  :
    ToString Gist
  :=
    ⟨fun g => s!"{g.street}@{g.lines.toNat}"⟩

end Gist
end Nlhe
