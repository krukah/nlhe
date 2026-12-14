namespace Nlhe

/-- Card suit. Strategically interchangeable: only the pattern of matches matters. -/
inductive Suit where
  | c | d | h | s
  deriving DecidableEq, Repr, Ord, Inhabited

namespace Suit

def all : Vector Suit 4 := #v[c, d, h, s]

def toFin : Suit → Fin 4
  | c => 0 | d => 1 | h => 2 | s => 3

def ofFin (i : Fin 4) : Suit := all[i.val]'i.isLt

theorem ofFin_toFin (x : Suit) : ofFin x.toFin = x := by cases x <;> rfl

theorem toFin_ofFin : ∀ i : Fin 4, (ofFin i).toFin = i := by decide

def symbol : Suit → Char
  | c => 'c' | d => 'd' | h => 'h' | s => 's'

def parse? (x : Char) : Option Suit := all.toList.find? fun suit => suit.symbol == x.toLower

instance : ToString Suit := ⟨fun suit => suit.symbol.toString⟩

end Suit
end Nlhe
