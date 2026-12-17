import Nlhe

open Nlhe

/-! The engine's `ordered/lehmer.rs` and `hands/board.rs` tests. -/

private def
  cards
    (s : String)
  :
    List Card
  :=
    ((Card.parseAll? s).getD [])

private def
  board
    (s : String)
  :
    Board
  :=
    (Board.ofList? (cards s)).getD .empty

-- sorted is the identity; reversed is the top code; every order of five round-trips
#guard Lehmer.of (cards "2c3d4h5s6c") = Lehmer.identity
#guard Lehmer.identity.arrange (Hand.ofList (cards "6c2c4h3d5s")) = cards "2c3d4h5s6c"
#guard (Lehmer.of (cards "2c3d")).toUInt8 = 0 ∧ (Lehmer.of (cards "3d2c")).toUInt8 = 1
#guard (Lehmer.of (cards "6c5s4h3d2c")).toUInt8 = 119
#guard (cards "AsKhQdJcTs").permutations.all fun l =>
  (Lehmer.of l).arrange (Hand.ofList l) = l
#guard ((cards "AsKhQdJcTs").permutations.map fun l => (Lehmer.of l).toUInt8).dedup.length = 120
#guard Lehmer.of [] = Lehmer.identity ∧ Lehmer.of (cards "7h") = Lehmer.identity

-- boards keep deal order
#guard Board.empty.toList = [] ∧ Board.empty.street = .pref
#guard toString (board "Qh5dTd") = "Qh 5d Td"
#guard (((board "Qh5dTd").deal? (cards "Ah")).bind (·.deal? (cards "2c"))).map toString = some "Qh 5d Td Ah 2c"
#guard (board "Qh5dTdAh2c").street = .rive
#guard toString ((board "Qh5dTdAh2c").upto .flop) = "Qh 5d Td"
#guard toString ((board "Qh5dTdAh2c").upto .turn) = "Qh 5d Td Ah"
#guard toString ((board "Qh5dTdAh2c").upto .pref) = "" ∧ (board "Qh5dTd").upto .rive = board "Qh5dTd"
#guard toString (board "Qh5dTdAh2c").undeal = "Qh 5d Td Ah"
#guard toString (board "Qh5dTdAh2c").undeal.undeal = "Qh 5d Td"
#guard (board "Qh5dTdAh2c").undeal.undeal.undeal = .empty
#guard let b := board "Qh5dTdAh2c"; b.continues b ∧ b.continues b.undeal ∧ b.continues .empty ∧ !b.undeal.continues b
#guard !(board "Qh5dTdAh").continues (board "Qh5d2s")
#guard (board "Qh5dTdAh2c").toHand = Hand.ofList (cards "Qh5dTdAh2c")
-- a repeated card or a size no street shows is not a board
#guard (Board.ofList? (cards "QhQhTd")).isNone ∧ (Board.ofList? (cards "Qh5d")).isNone

-- a sequence is its set and its order: three cards have six orders, each arranging them apart
#guard ((cards "Qh5dTd").permutations.filterMap fun l =>
  if valid : l.Nodup ∧ l.length ≤ 5 then some (HandSeq.equivList.symm ⟨l, valid⟩).order.1 else none).dedup.length = 6
#guard let s := HandSeq.equivList.symm ⟨cards "Qh5dTd", by decide, by decide⟩
  s.toList = cards "Qh5dTd" ∧ s.toHand = Hand.ofList (cards "5dTdQh")
