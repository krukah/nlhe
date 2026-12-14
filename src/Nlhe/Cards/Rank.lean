namespace Nlhe

/-- Card rank, deuce low and ace high. -/
inductive Rank where
  | two | three | four | five | six | seven | eight | nine | ten | jack | queen | king | ace
  deriving DecidableEq, Repr, Ord, Inhabited

namespace Rank

def all : Vector Rank 13 :=
  #v[two, three, four, five, six, seven, eight, nine, ten, jack, queen, king, ace]

def toFin : Rank → Fin 13
  | two => 0 | three => 1 | four => 2 | five => 3 | six => 4 | seven => 5 | eight => 6
  | nine => 7 | ten => 8 | jack => 9 | queen => 10 | king => 11 | ace => 12

def ofFin (i : Fin 13) : Rank := all[i.val]'i.isLt

theorem ofFin_toFin (r : Rank) : ofFin r.toFin = r := by cases r <;> rfl

theorem toFin_ofFin : ∀ i : Fin 13, (ofFin i).toFin = i := by decide

/-- One bit in a 13-bit rank mask. -/
def bit (r : Rank) : Nat := 1 <<< r.toFin.val

/-- Highest rank set in a 13-bit rank mask. -/
def ofMask? (mask : Nat) : Option Rank :=
  all.toList.reverse.find? fun r => mask.testBit r.toFin.val

def symbol : Rank → Char
  | two => '2' | three => '3' | four => '4' | five => '5' | six => '6' | seven => '7'
  | eight => '8' | nine => '9' | ten => 'T' | jack => 'J' | queen => 'Q' | king => 'K' | ace => 'A'

def parse? (c : Char) : Option Rank := all.toList.find? fun r => r.symbol == c.toUpper

instance : ToString Rank := ⟨fun r => r.symbol.toString⟩

end Rank
end Nlhe
