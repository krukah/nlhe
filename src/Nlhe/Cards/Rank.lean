import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.Basic
import Mathlib.Tactic.FinCases
import Style

namespace Nlhe

/-- Card rank, deuce low and ace high. An enumeration, so at runtime it is one byte holding
`0..13`, the engine's `#[repr(u8)]` layout. -/
inductive
  Rank
  where
  | two
  | three
  | four
  | five
  | six
  | seven
  | eight
  | nine
  | ten
  | jack
  | queen
  | king
  | ace
  deriving DecidableEq, Repr, Inhabited

namespace Rank

def
  all
  :
    Vector Rank 13
  :=
    #v[two, three, four, five, six, seven, eight, nine, ten, jack, queen, king, ace]

/-- The engine's `u8::from(rank)`. -/
def
  toFin
  :
    Rank → Fin 13
  | two   => 0
  | three => 1
  | four  => 2
  | five  => 3
  | six   => 4
  | seven => 5
  | eight => 6
  | nine  => 7
  | ten   => 8
  | jack  => 9
  | queen => 10
  | king  => 11
  | ace   => 12


/-- The engine's `Rank::from(u8)`, total because the index is in range. -/
def
  ofFin
    (i : Fin 13)
  :
    Rank
  :=
    all[i.val]'i.isLt

@[simp]
theorem
  ofFin_toFin
    (r : Rank)
  :
    ofFin r.toFin = r
  :=
    by
    cases r <;> rfl

@[simp]
theorem
  toFin_ofFin
  :
    ∀ i : Fin 13, (ofFin i).toFin = i
  :=
    by
    decide

theorem
  toFin_injective
  :
    Function.Injective toFin
  :=
    Function.LeftInverse.injective ofFin_toFin

/-- Ranks are `Fin 13`. -/
def
  equivFin
  :
    Rank ≃ Fin 13
  :=
    ⟨toFin, ofFin, ofFin_toFin, toFin_ofFin⟩

instance
  :
    Fintype Rank
  :=
    Fintype.ofEquiv (Fin 13) equivFin.symm

/-- Deuce lowest, ace highest: the engine's derived `Ord`. -/
instance
  :
    LinearOrder Rank
  :=
    LinearOrder.lift' toFin toFin_injective

theorem
  le_iff
    (a : Rank)
    (b : Rank)
  :
    a ≤ b ↔ a.toFin ≤ b.toFin
  :=
    Iff.rfl

theorem
  lt_iff
    (a : Rank)
    (b : Rank)
  :
    a < b ↔ a.toFin < b.toFin
  :=
    Iff.rfl

@[simp]
theorem
  card
  :
    Fintype.card Rank = 13
  :=
    by
    rw [Fintype.card_congr equivFin, Fintype.card_fin]

def
  symbol
  :
    Rank → Char
  | two   => '2'
  | three => '3'
  | four  => '4'
  | five  => '5'
  | six   => '6'
  | seven => '7'
  | eight => '8'
  | nine  => '9'
  | ten   => 'T'
  | jack  => 'J'
  | queen => 'Q'
  | king  => 'K'
  | ace   => 'A'

def
  parse?
    (c : Char)
  :
    Option Rank
  :=
    all.toList.find? fun r => r.symbol == c.toUpper

instance
  :
    ToString Rank
  :=
    ⟨fun r => r.symbol.toString⟩

end Rank
end Nlhe
