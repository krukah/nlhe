import Nlhe.Solve.Flagship
import Nlhe.Solve.Runout
import Solver.Check

/-!
The live solves held to account on one board. Prints what it finds and fails if any of it is off.
-/
open Nlhe Solver Solver.Check

instance
  :
    ToString (Witness 2)
  :=
    ⟨fun w ↦ s!"{w.actions}"⟩

section

variable
  (code : Encoding (holdem .pluribus 1))

abbrev
  Told
  :=
    Story .pluribus 1

def
  story
    (w : Witness 2)
  :
    Told
  :=
    .ofWitness .pluribus .snap w

/-- The hole cards a seat sees. -/
def
  hole
    (w : Witness 2)
  :
    Hole
  :=
    w.arr.pocket

def
  hero
    (w : Witness 2)
  :
    Fin 2
  :=
    (w.pov.seat?).getD 0

/-- Where a solve of the story starts, and the state that its line comes to. -/
def
  enter
    (story : Told)
  :
    Nest.State (offGrid .pluribus 1) × Nest.State (offGrid .pluribus 1)
  :=
    let line := story.script story.opening
    let root := (story.rewind story.opening).root line
    (root, line.foldl ((holdem .pluribus 1).nest (offGrid .pluribus 1)).apply root)

def
  raise
    (i : Fin 10)
  :
    LiveEdge
  :=
    .game (.raise i)

/-- What a bet reads as here. -/
def
  off
    (w     : Witness 2)
    (a     : Action)
    (depth : Nat)
  :
    LiveEdge
  :=
    (Detour.read .pluribus .snap w.head a depth).live w.head

/-- A solve starts where the street did, and plays every bet since: the grid's as an edge, and any other as
itself. -/
def
  starts
  :
    Unit → List Check
  :=
    fun _ ↦
      let script := fun w ↦ (story w).script (story w).opening
      let reads := fun name (w : Option (Witness 2)) (line : Witness 2 → List LiveEdge) ↦
        let holds := w.any fun w ↦ script w = line w && (enter (story w)).1.twin.told.isNone
        ({ name := s!"a solve starts {name}", found := s!"{(w.map (script · |>.length)).getD 0} edges", holds } : Check)
      let nuts := Runout.nuts
      let first := (Runout.facing nuts []).map (off · (.raise 10) 0)
      let second := (Runout.facing nuts [.raise 10]).map (off · (.raise 30) 1)
      [
        reads "where the street did" (Runout.facing nuts []) fun _ ↦ [.game .check],
        reads "before a bet of the grid's" (Runout.facing nuts [.raise 7]) fun _ ↦ [.game .check, raise 2],
        reads "before a bet that strays" (Runout.facing nuts [.raise 10]) fun _ ↦ .game .check :: first.toList,
        reads "before two that do" (Runout.facing nuts [.raise 10, .raise 30]) fun _ ↦
          .game .check :: first.toList ++ second.toList,
        reads "at the river, whatever came before" (Runout.river nuts [.raise 10, .call 10]) fun _ ↦ [.game .check],
        {
          name := "a bet that strays is itself"
          found := s!"{(first.toList ++ second.toList).length} bets"
          holds := (first.toList ++ second.toList).all fun | .off _ => true | _ => false
        }
      ]

def
  hands
    (n : Nat)
  :
    List (Witness 2)
  :=
    (List.range n).flatMap fun nth ↦ Runout.wander (Seed.nth ⟨0⟩ nth)

/-- However odd the bets, a solve comes to the decision with the very chips that are on the table. -/
def
  drifts
  :
    Unit → List Check
  :=
    fun _ ↦
      let past := (hands (2 ^ 9)).filter (·.head.street ≠ .pref)
      [every "a solve never drifts from the hand" past fun w ↦ (enter (story w)).2.twin.real.game = w.head]

/-- Past a bet of any size, the solve plays the menus that the real stacks leave, and asks the blueprint only
about ones that follow a bet of the grid's. -/
def
  trained
  :
    Unit → List Check
  :=
    fun _ ↦
      let before := Runout.facing Runout.nuts []
      let cases := before.toList.flatMap fun w ↦
        let g := w.head
        ((List.range g.toShove).drop g.toRaise).filter fun chips ↦ g.strays .pluribus (.raise chips) 0
      [
        every "a blueprint is asked only about states it was trained on" cases fun chips ↦
          before.any fun w ↦
            let start := story w
            let after := start.push .snap (.raise chips)
            let edge := (after.beats.back?.map (·.detour.edge)).getD .fold
            let state := (enter after).2
            let nested := code.nest (offGrid .pluribus 1)
            let seen := nested.publicOf state
            seen.told.getD seen.real = code.publicOf (start.real.follow edge)
              && (code.menu seen.real).edges.toList = (w.head.act (.raise chips)).choices .pluribus 1
      ]

/-- Rollouts follow the picks: the more a better hand leans to folds, the more a bluff is worth. -/
def
  rollouts
  :
    Unit → List Check
  :=
    fun _ ↦
      let value := fun (lean : Bias) (seed : Nat) ↦
        ((Runout.facing Runout.air []).map fun w ↦
          let twin : Twin (holdem .pluribus 1) := { real := (story w).real }
          let picks := #v[3, if lean = .fold then 1 else 2]
          (List.range (2 ^ 11)).foldl (init := 0.0) fun sum nth ↦
            sum + (rollout (.blank code) 1 picks twin ((Seed.nth ⟨0⟩ seed).nth nth))[(0 : Fin 2)] / 2048).getD 0
      [
        under "a bluff is worth more against folds than calls" (value .fold 0) (value .call 0)
      ]

/-- What a live solve does, over a blueprint that knows nothing. -/
def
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
        (solved code (.byHand _) (Runout.facing Runout.nuts [.raise 10]) seed (2 ^ 9)).map fun reaped ↦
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

/-- Every hand answers the bet that was made, and not the all-in the blueprint took it for. -/
def
  answers
  :
    Unit → List Check
  :=
    fun _ ↦
      let played := (Runout.facing Runout.nuts [.raise 150]).toList.flatMap fun w ↦
        ((holes .pluribus 1).hands (story w).real).toList.map fun hand ↦ (story w).strategy (.blank code) (hero w) hand
      [
        { name := "every hand has a strategy", found := s!"{played.length} hands", holds := played.length = 1128 },
        {
          name := "a bet told as all-in is called"
          found := toString ((played.map (·.map (·.1))).eraseDups)
          holds := played.all fun strategy ↦
            strategy.all (fun (a, _) ↦ a = .fold || a = .call 150) && strategy.length = 2
              && (strategy.foldl (init := (0.0 : Float)) (fun sum played ↦ sum + played.2) - 1).abs < 1e-5
        }
      ]

/-- Only the others are blocked by what the hero holds. -/
def
  blocks
  :
    Unit → List Check
  :=
    fun _ ↦
      let count := (Runout.seen 0 "AsAh" [.call 1]).map fun w ↦
        let line := (story w).line 0
        ((Profile.blank code).ranges (holes .pluribus 1) line).toList.map Array.size
      [{ name := "the hero blocks only the others", found := toString count, holds := count = some [1326, 1225] }]

/-- What a hand could have done adds up to one, though several sizes of the grid may be one bet. -/
def
  adds
  :
    Unit → List Check
  :=
    fun _ ↦
      let spots := (hands (2 ^ 7)).filter fun w ↦ (story w).told.game = (story w).real.game
      let actions := fun w : Witness 2 ↦
        let g := w.head
        ((g.choices .pluribus (story w).real.depth).filterMap fun e ↦ (g.actionize e).map g.snap).eraseDups
      let menu := fun w : Witness 2 ↦ w.head.choices .pluribus (story w).real.depth
      [
        {
          name := "several sizes may be one bet"
          found := s!"{spots.length} cases"
          holds := spots.any fun w ↦ (actions w).length < (menu w).length
        },
        every "the odds of every action add up" spots fun w ↦
          let total := (actions w).foldl (init := 0.0) fun sum action ↦
            let line := ((story w).push .snap action).line (hero w)
            match line.steps.back? with
            | some (state, edge) =>
              sum + (Profile.blank code).odds (code.infoOf state (hero w)) ((holdem .pluribus 1).same state edge)
            | none => sum
          (total - 1).abs < 1e-4
      ]

/-- A random hand and river on the board, played out by two players: what the first seat wins. -/
def
  play
    (players : Vector (Told → Fin 2 → Seed → Action) 2)
    (seed    : Seed)
  :
    Float
  :=
    let deck := (Hand.ofList Runout.turn).complement.cards
    let cards := choose 5 deck ((seed.nth 0).below (choices 5 deck.length - 1))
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

end

/-- Trees of the blueprint's own solve, from hands dealt afresh. -/
def
  trains
    (code : Encoding (holdem .pluribus 1))
  :
    Unit → List Check
  :=
    fun _ ↦
      let ledger := (flagship code).solve (2 ^ 15)
      let calls := fun cards : Hand ↦
        ((Runout.seen 1 (toString cards) [.shove 199]).bind fun w ↦
          ((story w).strategy ledger.profile 1 (hole w)).lookup .fold).map (1 - ·)
      let ranked := (HandIterator.of 2 (.ofList [])).toList.toArray.qsort fun a b ↦
        ((Strength.of? a).map Strength.key).getD 0 < ((Strength.of? b).map Strength.key).getD 0
      let quarter := fun nth ↦
        let called := (ranked.toList.drop (nth * 331) |>.take 331).filterMap calls
        called.foldl (· + ·) 0 / called.length.toFloat
      [
        under "how often aces fold to an all-in" 0.05 (1 - (calls (.ofList (Runout.parse "AsAh"))).getD 0),
        under "how often the worst quarter of hands calls one, against the best" (quarter 3 / 2) (quarter 0)
      ]

def
  main
  :
    IO UInt32
  :=
    do
      let table := Runout.table ()
      let code := Runout.code table
      IO.println s!"{table.size} hands bucketed"
      report [
        starts,
        drifts,
        trained code,
        rollouts code,
        strength code 7,
        strength code 10,
        settles code,
        remembers code,
        answers code,
        blocks code,
        adds code,
        robs code,
        trains code
      ]
