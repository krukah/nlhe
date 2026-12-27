import Nlhe.Cards.Deck.Choose
import Nlhe.Solve.Check.Hand
import Nlhe.Solve.Respond
import Nlhe.Solve.Story.Strategy

/-!
What a local best response takes off a blueprint that knows nothing.
-/
namespace Nlhe.Solve

open Solver Solver.Check

variable
  (code : Encoding (holdem .pluribus 1))

/-- A random hand and river on the board, played out by two players: what the first seat wins. -/
private def
  play
    (players : Vector (Told → Fin 2 → Seed → Action) 2)
    (seed    : Seed)
  :
    Float
  :=
    let (cards, _) := (Deck.ofHand (Hand.ofList Runout.turn).complement).sample 5 (seed.nth 0)
    let hole := fun nth ↦ (Hole.ofHand? (.ofList (cards.drop nth |>.take 2))).getD default
    let board := Runout.turn ++ cards.drop 4
    let rec
      go
      :
        Nat → Seed → Told → Float
      | 0, _, _ => 0
      | fuel + 1, seed, story =>
        let g := story.real.game
        match g.turn with
        | .terminal => .ofInt (g.payoff 0)
        | .chance =>
          let dealt := g.board.toList.length
          go fuel (seed.nth 0) (story.push .snap (.draw (.ofList (board.drop dealt |>.take story.real.due))))
        | .choice seat => go fuel (seed.nth 0) (story.push .snap (players[seat] story seat (seed.nth 1)))
    go 64 (seed.nth 1) (.read .pluribus .snap (Game.rootWith #v[hole 0, hole 2]) [])

/-- What a local best response takes off a blueprint that knows nothing, from the river on. The seats of a deal
are played both ways, so that its luck cancels out. -/
def
  robs
  :
    Unit → List Check
  :=
    fun _ ↦
      let blueprint := Profile.blank code
      let novice := fun (story : Told) (seat : Fin 2) (seed : Seed) ↦
        let strategy := story.strategy blueprint seat (story.real.game.seat seat).cards
        let mark := seed.uniform
        (strategy.foldl (init := (0.0, Action.fold)) fun (sum, found) (action, mass) ↦
          (sum + mass, if sum ≤ mark then action else found)).2
      let robber := fun (story : Told) (seat : Fin 2) (seed : Seed) ↦
        if story.real.game.street = .rive then respond blueprint .snap story seat seed else story.real.game.wait
      let deals := (List.range (2 ^ 8)).map fun nth ↦ Task.spawn fun _ ↦
        let seed := Seed.nth ⟨0⟩ nth
        (play #v[robber, novice] seed - play #v[novice, robber] seed) / 2
      let won := deals.map Task.get
      let mean := won.foldl (· + ·) 0 / won.length.toFloat
      let spread := (won.foldl (fun sum x ↦ sum + (x - mean) ^ 2) 0 / (won.length - 1).toFloat).sqrt
      let sure := 1.96 * spread / won.length.toFloat.sqrt
      [under s!"a response takes {fixed mean} chips a hand, give or take" mean sure]

end Nlhe.Solve
