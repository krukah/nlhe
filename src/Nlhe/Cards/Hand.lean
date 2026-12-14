import Nlhe.Cards.Card

namespace Nlhe

/-- An unordered set of cards as a 52-bit set, one bit per `Card.index`. The width is the deck:
there is no out-of-range bit to mask off. -/
structure Hand where
  bits : BitVec 52
  deriving DecidableEq, Inhabited

namespace Hand

def empty : Hand := ⟨0⟩

def full : Hand := ⟨BitVec.allOnes 52⟩

def ofCard (c : Card) : Hand := ⟨1#52 <<< c.index.val⟩

def union (a b : Hand) : Hand := ⟨a.bits ||| b.bits⟩

def inter (a b : Hand) : Hand := ⟨a.bits &&& b.bits⟩

def complement (h : Hand) : Hand := ⟨~~~h.bits⟩

def contains (h : Hand) (c : Card) : Bool := h.bits.getLsbD c.index.val

def disjoint (a b : Hand) : Bool := a.bits &&& b.bits == 0

def subset (a b : Hand) : Bool := a.bits &&& ~~~b.bits == 0

def remove (h : Hand) (c : Card) : Hand := ⟨h.bits &&& ~~~(ofCard c).bits⟩

def ofList (cards : List Card) : Hand := cards.foldl (fun h c => h.union (ofCard c)) empty

/-- The cards, low to high. -/
def cards (h : Hand) : List Card :=
  (List.range 52).filterMap fun i =>
    if lt : i < 52 then if h.bits.getLsbD i then some (Card.ofIndex ⟨i, lt⟩) else none else none

def size (h : Hand) : Nat := h.cards.length

/-- The cards of one suit. -/
def suited (h : Hand) (suit : Suit) : Hand := ofList (h.cards.filter (·.suit = suit))

/-- How many cards of one rank. -/
def count (h : Hand) (r : Rank) : Nat := h.cards.countP (·.rank = r)

/-- Suits collapsed away: a 13-bit mask of the ranks present. -/
def ranks (h : Hand) : Nat := h.cards.foldl (fun m c => m ||| c.rank.bit) 0

def parse? (s : String) : Option Hand := (Card.parseAll? s).map ofList

instance : ToString Hand := ⟨fun h => String.join (h.cards.map toString)⟩

instance : Repr Hand := ⟨fun h _ => toString h⟩

end Hand
end Nlhe
