import Nlhe.Cards.Rank
import Nlhe.Cards.Rank.Mask

namespace Nlhe

/-- Poker hand category, weakest first, carrying the ranks that define it. Kickers are held
apart in `Kickers`. Constructor order is strength order; `key` is that order as a number. -/
inductive
  Ranking
  where
  | highCard (hi : Rank)
  | onePair (pair : Rank)
  | twoPair (hi lo : Rank)
  | threeOAK (trips : Rank)
  | straight (top : Rank)
  | flush (hi : Rank)
  | fullHouse (trips pair : Rank)
  | fourOAK (quads : Rank)
  | straightFlush (top : Rank)
  deriving DecidableEq, Repr, Inhabited

namespace Ranking

/-- Order-preserving number: category first, then its ranks in order. -/
def
  key
  :
    Ranking → Nat
  | highCard hi => hi.toFin.val * 13
  | onePair pair => 169 + pair.toFin.val * 13
  | twoPair hi lo => 2 * 169 + hi.toFin.val * 13 + lo.toFin.val
  | threeOAK trips => 3 * 169 + trips.toFin.val * 13
  | straight top => 4 * 169 + top.toFin.val * 13
  | flush hi => 5 * 169 + hi.toFin.val * 13
  | fullHouse trips pair => 6 * 169 + trips.toFin.val * 13 + pair.toFin.val
  | fourOAK quads => 7 * 169 + quads.toFin.val * 13
  | straightFlush top => 8 * 169 + top.toFin.val * 13

instance
  :
    Ord Ranking
  :=
    ⟨fun a b => compare a.key b.key⟩

theorem
  key_lt
    (r : Ranking)
  :
    r.key < 1521
  :=
    by
    cases r <;> simp only [key] <;> omega

/-- Reads a ranking back from its key. -/
def
  ofKey
    (k : Nat)
  :
    Ranking
  :=
    let a := Rank.ofFin ⟨k % 169 / 13, by omega⟩
    let b := Rank.ofFin ⟨k % 13, by omega⟩
    match k / 169 with
    | 0 => highCard a
    | 1 => onePair a
    | 2 => twoPair a b
    | 3 => threeOAK a
    | 4 => straight a
    | 5 => flush a
    | 6 => fullHouse a b
    | 7 => fourOAK a
    | _ => straightFlush a

@[simp]
theorem
  ofKey_key
  :
    ∀ r : Ranking, ofKey r.key = r
  | highCard r => by
    revert r
    decide
  | onePair r => by
    revert r
    decide
  | twoPair a b => by
    revert a b
    decide
  | threeOAK r => by
    revert r
    decide
  | straight r => by
    revert r
    decide
  | flush r => by
    revert r
    decide
  | fullHouse a b => by
    revert a b
    decide
  | fourOAK r => by
    revert r
    decide
  | straightFlush r => by
    revert r
    decide

theorem
  key_injective
  :
    Function.Injective key
  :=
    fun a b same => by
      rw [← ofKey_key a, same, ofKey_key]

/-- Kickers that break ties within this category. A flush is compared over all five of its
cards, so it needs four; a straight's top card determines the rest. -/
def
  nKickers
  :
    Ranking → Nat
  | highCard _ | flush _ => 4
  | onePair _ => 3
  | threeOAK _ => 2
  | fourOAK _ | twoPair _ _ => 1
  | _ => 0

/-- Rank mask of the ranks the category itself already uses. -/
def
  used
  :
    Ranking → Nat
  | twoPair hi lo => hi.bit ||| lo.bit
  | highCard r | onePair r | fourOAK r | threeOAK r | flush r => r.bit
  | _ => 0

def
  label
  :
    Ranking → String
  | highCard _ => "High Card" | onePair _ => "Pair" | twoPair _ _ => "Two Pair"
  | threeOAK _ => "Trips" | straight _ => "Straight" | flush _ => "Flush"
  | fullHouse _ _ => "Full House" | fourOAK _ => "Quads" | straightFlush _ => "Str. Flush"

end Ranking
end Nlhe
