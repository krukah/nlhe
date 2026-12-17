import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Basic
import Style

namespace Nlhe

/-- Card suit. Strategically interchangeable: only the pattern of matches matters. An
enumeration, so at runtime it is one byte holding `0..4`, the engine's `#[repr(u8)]` layout. -/
inductive
  Suit
  where
  | c
  | d
  | h
  | s
  deriving DecidableEq, Repr, Inhabited

namespace Suit

def
  all
  :
    Vector Suit 4
  :=
    #v[c, d, h, s]

/-- The engine's `u8::from(suit)`. -/
def
  toFin
  :
    Suit → Fin 4
  | c => 0 | d => 1 | h => 2 | s => 3

/-- The engine's `Suit::from(u8)`, total because the index is in range. -/
def
  ofFin
    (i : Fin 4)
  :
    Suit
  :=
    all[i.val]'i.isLt

@[simp]
theorem
  ofFin_toFin
    (x : Suit)
  :
    ofFin x.toFin = x
  :=
    by
    cases x <;> rfl

@[simp]
theorem
  toFin_ofFin
  :
    ∀ i : Fin 4, (ofFin i).toFin = i
  :=
    by
    decide

theorem
  toFin_injective
  :
    Function.Injective toFin
  :=
    fun a b same => by
      rw [← ofFin_toFin a, same, ofFin_toFin]

/-- Suits are `Fin 4`. -/
def
  equivFin
  :
    Suit ≃ Fin 4
  :=
    ⟨toFin, ofFin, ofFin_toFin, toFin_ofFin⟩

instance
  :
    Fintype Suit
  :=
    Fintype.ofEquiv (Fin 4) equivFin.symm

/-- Clubs, diamonds, hearts, spades: the engine's derived `Ord`. -/
instance
  :
    LinearOrder Suit
  :=
    LinearOrder.lift' toFin toFin_injective

@[simp]
theorem
  card
  :
    Fintype.card Suit = 4
  :=
    by
    rw [Fintype.card_congr equivFin, Fintype.card_fin]

def
  symbol
  :
    Suit → Char
  | c => 'c' | d => 'd' | h => 'h' | s => 's'

def
  parse?
    (x : Char)
  :
    Option Suit
  :=
    all.toList.find? fun suit => suit.symbol == x.toLower

instance
  :
    ToString Suit
  :=
    ⟨fun suit => suit.symbol.toString⟩

end Suit
end Nlhe
