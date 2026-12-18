import Nlhe.Cards.Hole
import Nlhe.Evaluation.Strength
import Nlhe.Cards.Hand.AtLeast
import Nlhe.Cards.Hand.Ranks

namespace Nlhe

/-! Hand strength, searched strongest category first. -/

namespace Evaluator

/-- A-2-3-4-5. -/
def
  wheel
  :
    Nat
  :=
    0b1000000001111

/-- Highest rank, other than `skip`, held at least `n` times. -/
def
  oak
    (h    : Hand)
    (n    : Nat)
    (skip : Option Rank := none)
  :
    Option Rank
  :=
    Rank.all.toList.reverse.find? fun r => some r != skip && h.count r ≥ n

/-- The suit holding five or more cards. -/
def
  flushSuit
    (h : Hand)
  :
    Option Suit
  :=
    Suit.all.toList.find? fun suit => (h.of suit).size ≥ 5

/-- Top rank of the best five-card run in a rank mask; the wheel tops out at the five. -/
def
  run
    (ranks : Nat)
  :
    Option Rank
  :=
    let bits := ranks &&& (ranks <<< 1) &&& (ranks <<< 2) &&& (ranks <<< 3) &&& (ranks <<< 4)
    if bits &&& 0b1111111111111 ≠ 0 then Rank.ofMask? bits
    else if wheel &&& ranks = wheel then some .five
    else none

end Evaluator

end Nlhe
