import Nlhe.Cards.Hand

namespace Nlhe

/-- The cards not yet in play. -/
structure Deck where
  hand : Hand

namespace Deck

def full : Deck := ⟨.full⟩

def size (d : Deck) : Nat := d.hand.size

def contains (d : Deck) (c : Card) : Bool := d.hand.contains c

/-- The `k` lowest cards left: a deterministic deal for walks that never read the cards. -/
def lowest (d : Deck) (k : Nat) : List Card := d.hand.cards.take k

/-- Removes the `i`-th card left, counting from the lowest. -/
def pick (d : Deck) (i : Nat) : Option (Card × Deck) :=
  d.hand.cards[i]?.map fun c => (c, ⟨d.hand.remove c⟩)

/-- Draws one card uniformly. The generator is explicit: sampling is the only impurity a hand
has, and it stays in the signature. -/
def draw (d : Deck) (gen : StdGen) : Option (Card × Deck) × StdGen :=
  let (i, gen) := randNat gen 0 (d.size - 1)
  (d.pick i, gen)

/-- Draws `k` cards uniformly without replacement. -/
def deal (d : Deck) (gen : StdGen) : Nat → List Card × Deck × StdGen
  | 0 => ([], d, gen)
  | k + 1 =>
    match d.draw gen with
    | (none, gen) => ([], d, gen)
    | (some (c, d), gen) =>
      let (cs, d, gen) := deal d gen k
      (c :: cs, d, gen)

end Deck
end Nlhe
