import Nlhe

open Nlhe

/-! The engine's `history/` tests: arrangement, recall, witness, perfect. -/

private def
  dealt
  :
    Arrangement
  :=
    (Arrangement.ofList? ((Card.parseAll? "AsKhTd9c2sQh3d").getD [])).getD default

-- the hole is a set, shown low to high; the board keeps its deal order
#guard dealt.len = 7 ∧ dealt.street = .rive
#guard toString dealt = "Kh As Td 9c 2s Qh 3d"
#guard toString dealt.pocket = "KhAs" ∧ dealt.board.toList.length = 5
#guard (dealt.revealed .flop).map toString = ["Td", "9c", "2s"] ∧ (dealt.revealed .rive).map toString = ["3d"]
#guard dealt.draws.length = 3 ∧ (dealt.justify .flop).len = 5 ∧ (dealt.justify .flop).street = .flop
#guard ((dealt.justify .pref).justify .turn).len = 6 ∧ (dealt.justify .pref).street = .pref
#guard (Arrangement.ofList? ((Card.parseAll? "AsAsTd9c2s").getD [])).isNone
#guard (Arrangement.ofList? ((Card.parseAll? "AsKhTd9c").getD [])).isNone
-- relabelling suits keeps the isomorphism class; sorting keeps the observation
#guard Permutation.all.all fun p => Isomorphism.of (dealt.permuteBy p).observation == Isomorphism.of dealt.observation
#guard dealt.normalizeSorts.observation == dealt.observation
#guard Isomorphism.of dealt.canonical.observation == Isomorphism.of dealt.observation
#guard toString dealt.canonical.board = toString (dealt.canonical.board.sortStreets)

-- a limped preflop checks through to a flop the witness deals itself, the board it was dealt
private def
  limped
  :
    Option (Witness 2)
  :=
    (Witness.initial (.choice 0) dealt).push? (.call 1) >>= (·.push? .check)

#guard limped.map (·.head.street) = some .flop
#guard limped.map (·.board.map toString) = some ["Td", "9c", "2s"]
#guard limped.map (·.actions.length) = some 3 ∧ limped.map (·.aligned) = some false
-- undo takes back the check and the draw it made due
#guard (limped.map (·.undo.actions)) = some [.call 1]
-- walk reproduces the snap history, and Perfect replays the same line
private def
  bet
  :
    Option (Witness 2)
  :=
    limped >>= (·.push? (.raise 6)) >>= (·.push? (.call 6))

#guard bet.map (·.head.street) = some .turn
#guard bet.map (fun w => (Recall.walk w .pluribus).map (·.edge)) = bet.map (Recall.history · .pluribus .snap 0)
#guard bet.map (fun w => (Recall.walk w .pluribus).getLast?.map (·.game.board.toHand)) =
  some (some (Hand.ofList (dealt.revealed .flop)))
#guard bet.map (Hand.ofList ∘ Recall.dealt) = some (Hand.ofList (dealt.revealed .flop ++ dealt.revealed .turn))
#guard bet.map (·.decisions .pref) = some [.call 1, .check] ∧ bet.map (·.decisions .flop) = some [.raise 6, .call 6]
#guard bet.map (·.aggressor) = some (some 1)
#guard bet.map (fun w => (w.truncate .pref).actions) = limped.map (·.actions)
#guard bet.map (fun w => (Perfect.ofWitness w (Hole.placeholder 3)).actions) = bet.map (·.actions)
#guard bet.map (fun w => Recall.head (Perfect.ofWitness w (Hole.placeholder 3)) |>.street) = some .turn
#guard bet.map (fun w => ((Perfect.ofWitness w (Hole.placeholder 3)).erase 0).map (·.actions)) =
  bet.map (some ·.actions)
