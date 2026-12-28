import Nlhe.Solve.Check.Hand
import Nlhe.Solve.Spot
import Std.Data.HashMap

/-!
Live solves over a blueprint that knows nothing.
-/
namespace Nlhe.Solve

open Solver Solver.Check

variable
  (code : Encoding (holdem .pluribus 1))

/-- What a live solve does, over a blueprint that knows nothing. -/
private def
  solved
    (grain : Grain (nestedHoles .pluribus 1))
    (w     : Option (Witness 2))
    (seed  : Nat)
    (trees : Nat)
  :
    List (Reaped LiveEdge)
  :=
    ((w.bind fun w ↦
      let spot := Spot.enter (.blank code) grain (story w) (hero w) (seed := Seed.nth ⟨0⟩ seed)
      spot.solve trees (hole w)).map (·.reaped.toList)).getD []

/-- The live solve, off the grid and on it, knows a set from nothing at all. -/
def
  strength
    (bet : Nat)
  :
    Unit → List Check
  :=
    fun _ ↦
      let folds := fun hole ↦
        ((solved code (.byBucket _) (Runout.facing hole [.raise bet]) 0 (2 ^ 10)).filter (·.edge = .game .fold)).foldl
          (· + ·.policy) 0
      [
        under s!"facing {bet}, how often a set folds" 0.05 (folds Runout.nuts),
        under s!"facing {bet}, how often nothing calls" 0.5 (1 - folds Runout.air)
      ]

/-- A solve is its seed's. -/
def
  settles
  :
    Unit → List Check
  :=
    fun _ ↦
      let bits := fun seed ↦
        (solved code (bySuits _) (Runout.facing Runout.nuts [.raise 10]) seed (2 ^ 9)).map fun reaped ↦
          (reaped.policy.toBits, reaped.value.toBits)
      let (first, other) := (bits 3, bits 4)
      [{ name := "another seed is another solve", found := s!"{first.length} edges", holds := first ≠ other }]

/-- The blueprint here knows nothing, so what the last solve did with each hand is all that tells one from
another once the street is over. -/
def
  remembers
  :
    Unit → List Check
  :=
    fun _ ↦
      let blueprint := Profile.blank code
      let found : Option (Float × Float) := do
        let turn ← Runout.facing Runout.nuts []
        let river ← Runout.river Runout.nuts [.raise 7, .call 7]
        let first := Spot.enter blueprint (.byBucket _) (story turn) 0
        let ledger := first.subgame.solve (2 ^ 8)
        let bet := fun hand ↦ do
          let harvest ← first.harvest ledger hand
          let reaped ← harvest.reaped.find? (·.edge = raise 2)
          pure (hand, reaped.policy)
        let hands := (HandIterator.of 2 (.ofList [])).toList.filterMap Hole.ofHand?
        let wrote : Std.HashMap Hole Float := .ofList (hands.filterMap bet)
        let diary : Diary Hole := fun nth ↦
          if nth = ((story turn).line 0).steps.size then some fun hand ↦ wrote.getD hand 0 else none
        let second := Spot.enter blueprint (.byBucket _) (story river) 0 diary
        let mine : Range Hole := (second.subgame.ranges[(0 : Fin 2)]).normalize
        let theirs : Range Hole := (second.subgame.ranges[(1 : Fin 2)]).normalize
        let kept := Range.normalize (mine.map fun (hand, _) ↦ (hand, wrote.getD hand 0))
        let drift := (mine.zip kept).foldl (fun most (a, b) ↦ max most (a.2 - b.2).abs) 0
        let most := mine.foldl (fun most held ↦ max most held.2) 0
        pure (drift, most * theirs.size.toFloat)
      [
        under "a river solve starts from what the turn's played" 1e-5 ((found.map (·.1)).getD 1),
        under "and knows who bet, over even odds" ((found.map (·.2)).getD 0) 1.5
      ]

/-- However short its time, a solve has something to say of the decision. -/
def
  hurries
  :
    BaseIO (List Check)
  :=
    do
      let some w := Runout.facing Runout.nuts [] | return []
      let spot := Spot.enter (.blank code) (.byBucket _) (story w) (hero w)
      let ledger ← spot.subgame.spend 100
      let holds := (spot.harvest ledger (hole w)).any (0 < ·.visits)
      return [{ name := "a solve on a clock answers", found := "in a tenth of a second", holds }]

end Nlhe.Solve
