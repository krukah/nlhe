import Nlhe.Cards.Deck.Choose
import Nlhe.Solve.Holdem
import Solver.Train.Trainer

/-!
The blueprint's solve: linear CFR with the Pluribus way of sampling, over hands dealt afresh.
-/
namespace Nlhe

/-- A hand with both blinds posted, its hole cards dealt by `seed`. -/
private def
  shuffled
    (r      : Regime)
    (rivals : Nat)
    (seed   : Solver.Seed)
  :
    Node r (rivals + 1)
  :=
    let deal := (List.finRange (rivals + 1)).foldl (init := (Deck.full, #[], seed)) fun (deck, out, seed) _ ↦
      let (two, deck) := deck.sample 2 (seed.nth 0)
      (deck, out.push ((Hole.ofHand? (.ofList two)).getD default), seed.nth 1)
    let holes := Vector.ofFn fun i : Fin (rivals + 1) ↦ deal.2.1.getD i default
    ⟨.start 0 (.replicate _ buyIn) holes, []⟩

/-- Trees of this blueprint solve start from a fresh deal, a batch of 128 at a time. -/
def
  flagship
    {r        : Regime}
    {rivals   : Nat}
    (code     : Solver.Encoding (holdem r rivals))
    (sampling : Solver.Sampling := .pluribus)
    (extra    : Nat := 127)
  :
    Solver.Trainer code
  :=
    {
      root := fun _ seed ↦ shuffled r rivals seed
      rule := { regrets := .linear, weights := .linear }
      sampling
      extra
    }

end Nlhe
