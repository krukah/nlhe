import Nlhe.Cards.Hand
import Nlhe.Evaluation.Strength

namespace Nlhe

/-! Hand strength, searched strongest category first. -/

namespace Evaluator

/-- A-2-3-4-5. -/
def wheel : Nat := 0b1000000001111

/-- Highest rank, other than `skip`, held at least `n` times. -/
def oak (h : Hand) (n : Nat) (skip : Option Rank := none) : Option Rank :=
  Rank.all.toList.reverse.find? fun r => some r != skip && h.count r ≥ n

/-- The suit holding five or more cards. -/
def flushSuit (h : Hand) : Option Suit := Suit.all.toList.find? fun suit => (h.of suit).size ≥ 5

/-- Top rank of the best five-card run in a rank mask; the wheel tops out at the five. -/
def run (ranks : Nat) : Option Rank :=
  let bits := ranks &&& (ranks <<< 1) &&& (ranks <<< 2) &&& (ranks <<< 3) &&& (ranks <<< 4)
  if bits &&& 0b1111111111111 ≠ 0 then Rank.ofMask? bits
  else if wheel &&& ranks = wheel then some .five
  else none

def straightFlush (h : Hand) : Option Ranking := do
  let suit ← flushSuit h
  let top ← run (h.of suit).ranks.toNat
  pure (.straightFlush top)

def fourOAK (h : Hand) : Option Ranking := (oak h 4).map .fourOAK

def fullHouse (h : Hand) : Option Ranking := do
  let trips ← oak h 3
  let pair ← oak h 2 (some trips)
  pure (.fullHouse trips pair)

def flush (h : Hand) : Option Ranking := do
  let suit ← flushSuit h
  let hi ← Rank.ofMask? (h.of suit).ranks.toNat
  pure (.flush hi)

def straight (h : Hand) : Option Ranking := (run h.ranks.toNat).map .straight

def threeOAK (h : Hand) : Option Ranking := (oak h 3).map .threeOAK

/-- Two pair, or the one pair it degrades to. -/
def pairs (h : Hand) : Option Ranking :=
  (oak h 2).map fun hi =>
    match oak h 2 (some hi) with
    | some lo => .twoPair hi lo
    | none => .onePair hi

def highCard (h : Hand) : Option Ranking := (oak h 1).map .highCard

/-- The best category in the hand. Only the empty hand has none. -/
def ranking? (h : Hand) : Option Ranking :=
  straightFlush h <|> fourOAK h <|> fullHouse h <|> flush h <|> straight h <|> threeOAK h <|> pairs h
    <|> highCard h

/-- Keeps the `n` highest bits of a rank mask. -/
def highest (mask n : Nat) : Nat :=
  ((Rank.all.toList.reverse.filter fun r => mask.testBit r.toFin.val).take n).foldl (fun m r => m ||| r.bit) 0

/-- Ranks that may serve as kickers. A flush draws its kickers from the flush suit alone, or an
off-suit card could outrank a card that is in the flush. -/
def eligible (h : Hand) (value : Ranking) : Nat :=
  let pool :=
    match value with
    | .flush _ => ((flushSuit h).map fun suit => (h.of suit).ranks.toNat).getD 0
    | _ => h.ranks.toNat
  pool &&& (0b1111111111111 ^^^ value.used)

def kickers (h : Hand) (value : Ranking) : Kickers :=
  match value.nKickers with
  | 0 => .empty
  | n => ⟨BitVec.ofNat 13 (highest (eligible h value) n)⟩

end Evaluator

/-- Evaluates a hand. Only the empty hand has no strength. -/
def Strength.of? (h : Hand) : Option Strength :=
  (Evaluator.ranking? h).map fun value => .mk value (Evaluator.kickers h value)

/-- Evaluates a hand, reading the empty hand as the weakest strength there is. -/
def Strength.of (h : Hand) : Strength := (Strength.of? h).getD (.mk (.highCard .two) .empty)

end Nlhe
