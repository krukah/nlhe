import Nlhe

open Nlhe

/-! The engine's hindsight, field and public tests (`info/hindsight/*.rs`, `info/field.rs`,
`state/public.rs`), heads-up. -/

/-- The engine's `Gist::river()`: a hand to the river, nearest edge first. -/
private def
  river
  :
    List Edge
  :=
    [.opening 1, .call, .draw, .check, .raise 2, .call, .draw, .check, .check, .draw, .check].reverse

private def
  edges
    (p : Path w)
  :
    List Edge
  :=
    p.toList

-- myopic.rs
#guard edges (Myopic.recall river).subgame = [.check]
#guard Myopic.unpack (Myopic.recall river).words = Myopic.recall river

-- line.rs
#guard ([.check, .check].foldl Line.push {}).byte 2 = 0
#guard let l := [.check, .raise 2, .call].reverse.foldl Line.push {}
  l.cappedRaises = 1 ∧ (l.raiser 2).map (·.val) = some 1
#guard let l := [.raise 2, .raise 5, .shove].reverse.foldl Line.push {}
  l.cappedRaises = 2 ∧ (l.raiser 2).map (·.val) = some 0

-- gist.rs
#guard let g := Gist.recall 2 40 river
  edges g.street.subgame = [.check] ∧ g.byte 0 = 6 ∧ g.byte 1 = 0 ∧ g.byte 2 = (1 ||| (1 % 2 + 1) <<< 2).toUInt8
    ∧ g.byte 3 = (1 ||| 1 <<< 2 : Nat).toUInt8
#guard Gist.recall 2 0 [] = default
#guard Gist.unpack (Gist.recall 2 40 river).words = Gist.recall 2 40 river

-- initiative.rs
#guard let i := Initiative.recall 2 40 river
  edges i.gist.street.subgame = [.check] ∧ i.gist.byte 0 = 6 ∧ i.gist.byte 1 = 0 ∧ i.gist.byte 2 = 0

-- verbatim.rs
#guard let v := Verbatim.recall river
  edges v.street.subgame = [.check] ∧ edges v.earlier = (river.drop 2).reverse
#guard Verbatim.unpack (Verbatim.recall river).words = Verbatim.recall river

-- field.rs: live round-trips its u16, counts and contains; seats ascend
#guard let live := Live.ofList [0, 2, 5]
  Live.ofUInt16 live.toUInt16 = live ∧ live.count = 3 ∧ live.contains 0 ∧ !live.contains 1 ∧ live.contains 5
#guard (Live.ofList [5, 0, 2]).seats = [0, 2, 5]
#guard (default : Field 2).toInt32 = 0
#guard let f : Field 6 := .new (Live.ofList [0, 3, 4]) 3; f.hero = some 3 ∧ f.count = 3
-- three-handed: a fold leaves the folder out of the field
#guard let g : Game 3 := Game.start 0 #v[buyin, buyin, buyin] #v[.placeholder 0, .placeholder 1, .placeholder 2]
  let offset := (g.actorIdx.val + 3 - g.dealer.val) % 3
  (g.act .fold).field.count = 2 ∧ !(g.act .fold).field.live.contains offset

-- public.rs
#guard (Public.observe .pluribus Game.root [] : Public 2).menu.length = 7
#guard let p : Public 2 := ⟨⟨.ofList [.check, .raise 2, .raise 5]⟩, ∅, default⟩; p.aggression = 2
#guard let p : Public 2 := ⟨default, .ofList [.fold, .call, .shove], default⟩; p.menu.length = 3
#guard let p : Public 2 := ⟨⟨.ofList [.check, .check]⟩, ∅, default⟩; edges p.subgame = [.check, .check]
