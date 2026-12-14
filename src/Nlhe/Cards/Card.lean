import Nlhe.Cards.Rank
import Nlhe.Cards.Suit

namespace Nlhe

/-- A playing card. The 52 cards map bijectively onto `Fin 52` as `4 * rank + suit`. -/
structure Card where
  rank : Rank
  suit : Suit
  deriving DecidableEq, Repr, Inhabited

namespace Card

/-- Position in a sorted deck, `2c = 0` through `As = 51`. -/
def index (c : Card) : Fin 52 :=
  ⟨4 * c.rank.toFin.val + c.suit.toFin.val, by
    have := c.rank.toFin.isLt
    have := c.suit.toFin.isLt
    omega⟩

def ofIndex (i : Fin 52) : Card :=
  ⟨Rank.ofFin ⟨i.val / 4, by have := i.isLt; omega⟩, Suit.ofFin ⟨i.val % 4, by omega⟩⟩

theorem ofIndex_index (c : Card) : ofIndex c.index = c := by
  cases c with
  | mk rank suit => cases rank <;> cases suit <;> rfl

theorem index_ofIndex : ∀ i : Fin 52, (ofIndex i).index = i := by decide

theorem index_injective {a b : Card} (h : a.index = b.index) : a = b := by
  rw [← ofIndex_index a, ← ofIndex_index b, h]

instance : Ord Card := ⟨fun a b => compare a.index b.index⟩

instance : ToString Card := ⟨fun c => s!"{c.rank}{c.suit}"⟩

/-- Reads `"As"`. -/
def parse? : List Char → Option Card
  | [r, s] => do pure ⟨← Rank.parse? r, ← Suit.parse? s⟩
  | _ => none

/-- Reads concatenated cards, `"AsKh 2c"`, ignoring whitespace. -/
def parseAll? (s : String) : Option (List Card) :=
  go (s.toList.filter fun c => !c.isWhitespace)
where
  go : List Char → Option (List Card)
    | [] => some []
    | r :: s :: rest => do
      let card ← parse? [r, s]
      let tail ← go rest
      pure (card :: tail)
    | _ => none

end Card
end Nlhe
