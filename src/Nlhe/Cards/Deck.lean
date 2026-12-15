import Nlhe.Cards.Hole

namespace Nlhe

/-- The cards not yet in play, laid out as in the engine: one `Hand` word. The layout is
private; outside this file a deck is its `toHand` (`equivHand : Deck ≃ Hand`). -/
structure Deck where
  private ofHand' ::
  private hand : Hand

namespace Deck

/-- The engine's `Deck::from(hand)`. -/
def ofHand (h : Hand) : Deck := ⟨h⟩

/-- The engine's `Hand::from(deck)`. -/
def toHand (d : Deck) : Hand := d.hand

@[simp] theorem toHand_ofHand (h : Hand) : (ofHand h).toHand = h := rfl

@[simp] theorem ofHand_toHand (d : Deck) : ofHand d.toHand = d := rfl

/-- A deck is the hand of cards left in it. -/
def equivHand : Deck ≃ Hand := ⟨toHand, ofHand, ofHand_toHand, toHand_ofHand⟩

/-- The engine's `Deck::new()`. -/
def full : Deck := ⟨.full⟩

def size (d : Deck) : Nat := d.hand.size

def contains (d : Deck) (c : Card) : Bool := d.hand.contains c

/-- The `k` lowest cards left: a deterministic deal for walks that never read the cards. -/
def lowest (d : Deck) (k : Nat) : List Card := d.hand.cards.take k

/-- The two lowest cards left as a hole, and the deck without them; none with fewer than two
left. -/
def lowestHole? (d : Deck) : Option (Hole × Deck) :=
  (Hole.ofHand? (Hand.ofList (d.lowest 2))).map fun h => (h, ⟨d.hand.inter h.toHand.complement⟩)

/-- Removes the `i`-th card left, counting from the lowest. -/
def pick (d : Deck) (i : Nat) : Option (Card × Deck) :=
  d.hand.cards[i]?.map fun c => (c, ⟨d.hand.remove c⟩)

theorem pick_some {d : Deck} {i : Nat} {c : Card} {d' : Deck} (eq : d.pick i = some (c, d')) :
    d.toHand.contains c = true ∧ d'.toHand = d.toHand.remove c := by
  simp only [pick, Option.map_eq_some_iff, Prod.mk.injEq] at eq
  obtain ⟨c', mem, rfl, rfl⟩ := eq
  exact ⟨(Hand.mem_cards _ _).mp (List.mem_of_getElem? mem), rfl⟩

/-- Draws one card uniformly: the engine's `deck.draw(rng)`. The generator is explicit: sampling
is the only impurity a hand has, and it stays in the signature. -/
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

/-- Draws a hole: the engine's `deck.hole(rng)`. -/
def hole (d : Deck) (gen : StdGen) : Option (Hole × Deck) × StdGen :=
  match d.deal gen 2 with
  | ([a, b], d, gen) => ((Hole.ofCards? a b).map (·, d), gen)
  | (_, _, gen) => (none, gen)

end Deck
end Nlhe
