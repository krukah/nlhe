import Nlhe

open Nlhe

private def
  play
    {n    : Nat}
    (g    : Game n)
    (line : List Action)
  :
    Option (Game n)
  :=
    line.foldlM (fun g a => g.apply? a) g

/-- Deals the next street off the top of the deck. -/
private def
  runout
    {n : Nat}
    (g : Game n)
  :
    Game n
  :=
    g.act (.draw (Game.runout g))

private def
  root3
  :
    Game 3
  :=
    Game.start 0 #v[buyIn, buyIn, buyIn] #v[.placeholder 0, .placeholder 1, .placeholder 2]

private def
  root
  :
    Game 2
  :=
    Game.root

-- test_root
#guard root.street = .pref ∧ root.actor.state = .betting ∧ root.pot = 3 ∧ root.turn = .choice root.dealer
#guard root.total = 400 ∧ root.effective = 198 ∧ root.banked = 0
-- min_raise_size
#guard root.toRaise = 3 ∧ (root.act (.raise 3)).toRaise = 4
-- legal_preflop_options, legal_bb_can_check
#guard root.options = [.raise 3, .shove 199, .call 1, .fold]
#guard (root.act (.call 1)).options = [.raise 2, .shove 198, .check]
#guard root.options.all root.isAllowed ∧ (root.act (.call 1)).options.all (root.act (.call 1)).isAllowed
#guard !root.isAllowed .check ∧ !root.isAllowed (.raise 2) ∧ !root.isAllowed (.raise 199) ∧ root.isAllowed (.raise 198)
#guard !root.isAllowed (.call 2) ∧ !root.isAllowed (.draw root.runout)
-- everyone_folds_pref, stacks_after_fold
#guard (root.act .fold).mustStop ∧ (root.act .fold).turn = .terminal
#guard (root.act .fold).settlements.toList.map (·.pnl.reward) = [0, 3]
#guard (root.act .fold).payoff 0 = -1 ∧ (root.act .fold).payoff 1 = 1
-- raise_reraise
#guard ((root.act (.raise 3)).act (.raise 4)).turn = .choice 0
#guard !((root.act (.raise 3)).act (.raise 4)).isEveryoneAlright
-- allin_showdown
#guard ((root.act (.shove 199)).act (.shove 198)).isEveryoneShoving
#guard ((root.act (.shove 199)).act (.shove 198)).mustDeal
-- snap
#guard root.snap (.raise 100000) = .shove 199 ∧ root.snap (.raise 199) = .shove 199
#guard root.snap (.raise 1) = .raise 3 ∧ root.snap (.raise 10) = .raise 10
#guard root.snap .check = .call 1 ∧ (root.act (.call 1)).snap .fold = .check

/-- The line of `history_of_checks`: limp, check, check it down to a turn bet and call. -/
private def
  checked
  :
    List (Game 2)
  :=
    let a := root.act (.call 1)
    let b := a.act .check
    let c := runout b
    let d := (c.act .check).act .check
    let e := runout d
    let f := (e.act .check).act (.raise 4)
    let g := f.act (.call 4)
    let river := runout g
    let i := (river.act .check).act .check
    [a, b, c, d, e, f, g, river, i]

#guard checked.map (·.pot) = [4, 4, 4, 4, 4, 8, 12, 12, 12]
#guard checked.map (·.street) = [.pref, .pref, .flop, .flop, .turn, .turn, .turn, .rive, .rive]
#guard checked.map (·.mustDeal) = [false, true, false, true, false, false, true, false, false]
#guard checked.map (·.mustStop) = [false, false, false, false, false, false, false, false, true]
#guard checked.map (·.isEveryoneTouched) = [false, true, false, true, false, true, true, false, true]
#guard checked.all (·.total = 400)
#guard (checked.getLast?.map fun g => (g.settlements.toList.map (·.pnl.reward)).sum) = some 12
-- postflop the big blind acts first
#guard (runout ((root.act (.call 1)).act .check)).turn = .choice 1
-- an illegal line is refused
#guard (play root [.call 1, .check, .check]).isNone ∧ (play root [.call 1, .check]).isSome

-- three_player_root, three_player_call_around
#guard root3.pot = 3 ∧ root3.turn = .choice 0 ∧ root3.total = 600
#guard (play root3 [.call 2, .call 1]).map (·.isEveryoneTouched) = some false
#guard (play root3 [.call 2, .call 1, .check]).map (fun g => (g.mustDeal, g.pot)) = some (true, 6)
-- three_player_fold_to_terminal
#guard (play root3 [.fold, .fold]).map (·.mustStop) = some true
#guard (play root3 [.fold, .fold]).map (fun g => g.settlements.toList.map (·.won)) = some [0, -1, 1]

/-- `three_player_short_allin_min_raise_pins_lenient_rule` -/
private def
  short
  :
    Option (Game 3)
  :=
    play (Game.start 0 #v[200, 200, 13] #v[.placeholder 0, .placeholder 1, .placeholder 2])
      [.raise 10, .call 9, .shove 11]

#guard short.map (·.turn) = some (.choice 0) ∧ short.map (·.toRaise) = some 6
#guard short.map (·.total) = some 413

-- the full game tree exists at the root, heads-up and three-handed
example
  :
    Tree root
  :=
    root.tree
example
  :
    Tree root3
  :=
    root3.tree
-- and below any state at all
example
  (n : Nat)
  (g : Game n)
  :
    Tree g
  :=
    g.tree
