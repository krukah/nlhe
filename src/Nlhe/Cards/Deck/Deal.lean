import Nlhe.Cards.Deck
import Nlhe.Cards.Deck.Pick

namespace Nlhe

namespace Deck

/-- Draws one card uniformly: the engine's `deck.draw(rng)`. The generator is explicit: sampling
is the only impurity a hand has, and it stays in the signature. -/
def
  draw
    (d   : Deck)
    (gen : StdGen)
  :
    Option (Card × Deck) × StdGen
  :=
    let (i, gen) := randNat gen 0 (d.size - 1)
    (d.pick i, gen)

/-- Draws `k` cards uniformly without replacement. -/
def
  deal
    (d   : Deck)
    (gen : StdGen)
  :
    Nat → List Card × Deck × StdGen
  | 0 => ([], d, gen)
  | k + 1 =>
    match d.draw gen with
    | (none, gen) => ([], d, gen)
    | (some (c, d), gen) =>
      let (cs, d, gen) := deal d gen k
      (c :: cs, d, gen)

/-- Draws a hole: the engine's `deck.hole(rng)`. -/
def
  hole
    (d   : Deck)
    (gen : StdGen)
  :
    Option (Hole × Deck) × StdGen
  :=
    match d.deal gen 2 with
    | ([a, b], d, gen) => ((Hole.ofCards? a b).map (·, d), gen)
    | (_, _, gen) => (none, gen)

end Deck
end Nlhe
