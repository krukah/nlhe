import Nlhe

open Nlhe

private def root : Game 2 := Game.root

#guard (Regime.pluribus.sizes .pref 0).map toString = ["2bb", "3bb", "4bb", "5bb"]
#guard (Regime.pluribus.sizes .flop 0).map toString = ["1:4", "1:2", "1:1", "2:1"]
#guard (Regime.pluribus.sizes .rive 2).map toString = ["1:1"] ∧ Regime.pluribus.sizes .rive 4 = []
#guard (Regime.taper.sizes .rive 1) = [] ∧ (Regime.narrow.sizes .flop 0).map toString = ["1:2", "1:1"]
#guard (Regime.slumbot.sizes .pref 0).map toString = ["1:2", "1:1"]
#guard (root.choices .pluribus 0).map toString = ["2bb", "3bb", "4bb", "5bb", "!", "*", "F"]
#guard (root.choices .pluribus 1).map toString = ["1:1", "2:1", "3:1", "!", "*", "F"]
#guard (root.choices .pluribus 4).map toString = ["!", "*", "F"]
#guard root.actionize (.opening 1) = some (.raise 6) ∧ root.actionize .call = some (.call 1)
#guard root.edgify .pluribus 0 (.raise 7) = .opening 1 ∧ root.edgify .pluribus 0 (.raise 9) = .opening 2
#guard root.edgify .pluribus 9 (.raise 7) = .shove ∧ root.edgify .pluribus 0 (.blind 2) = .call
#guard (root.follow (.opening 1)).pot = 9 ∧ (root.follow .fold).mustStop
#guard (root.follow .draw).pot = root.pot
#guard ((root.follow .call).follow .check).mustDeal
#guard (((root.follow .call).follow .check).follow .check).street = .flop
#guard Path.aggression [.call, .opening 0, .raise 5, .draw, .check, .raise 2] = 1
#guard Path.unpack (Path.pack [.call, .opening 3, .raise 9, .shove, .fold]) =
  [.call, .opening 3, .raise 9, .shove, .fold]
#guard Path.pack [.fold, .check] = 2 + 32 * 3
#guard (Node.root .pluribus).menu.length = 7 ∧ ((Node.root .pluribus).follow .fold).menu = []
