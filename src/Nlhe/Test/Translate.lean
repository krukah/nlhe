import Nlhe

open Nlhe

/-! The engine's `translate/` tests, `Size::translate` and `Game::translate`. -/

private def
  unit
    (xs : List ℚ)
  :
    Nlhe.Lattice Unit
  :=
    (Lattice.ofList? (xs.map (·, ()))).get!

private def
  named
  :
    Nlhe.Lattice String
  :=
    (Lattice.ofList? [(2, "hi"), (1 / 2, "lo"), (1, "mid")]).get!

-- construction sorts, and refuses empty or repeated scalars
#guard (unit [1 / 2, 1, 2]).scalars = [1 / 2, 1, 2] ∧ (unit [1 / 2, 1, 2]).len = 3
#guard named.scalars = [1 / 2, 1, 2]
#guard (Lattice.ofList? ([] : List (ℚ × Unit))).isNone
#guard (Lattice.ofList? [((1 : ℚ), ()), (1, ())]).isNone
-- brackets clamp at the ends and straddle inside
#guard let l := unit [1 / 2, 1, 2]; [1 / 10, 1 / 2].all fun x => (l.bracket x).low.val = 0 ∧ (l.bracket x).high.val = 0
#guard let l := unit [1 / 2, 1, 2]; [2, 3].all fun x => (l.bracket x).low.val = 2 ∧ (l.bracket x).high.val = 2
#guard let b := (unit [1 / 2, 1, 2]).bracket (3 / 4); b.low.val = 0 ∧ b.high.val = 1
#guard let l := unit [1 / 2, 1]
  l.pharmonic (l.bracket (3 / 4)) (3 / 4) = (1 - 3 / 4) * (1 + 1 / 2) / ((1 - 1 / 2) * (1 + 3 / 4))
-- snap is nearest; phargmax its likelier side; harmonic clamps outside and draws inside
#guard let l := unit [1 / 2, 1, 2]; [(2 / 5, 0), (4 / 5, 1), (3, 2)].all fun (x, i) => (l.snap x).val = i
#guard let l := unit [1 / 2, 1]; (l.phargmax (11 / 20)).val = 0 ∧ (l.phargmax (19 / 20)).val = 1
#guard let l := unit [1 / 2, 1, 2]; (List.range 10).all fun k =>
  (l.harmonic (1 / 10) (k / 10)).val = 0 ∧ (l.harmonic 10 (k / 10)).val = 2
#guard let l := unit [1 / 2, 1]; let p := l.pharmonic (l.bracket (3 / 4)) (3 / 4)
  (l.harmonic (3 / 4) (p - 1 / 1000)).val = 0 ∧ (l.harmonic (3 / 4) p).val = 1
-- resolve hands back the payload; exact snaps only within 5% of an anchor
#guard Translation.snap.resolve (2 / 5) named (0 : Nat) 0 = .snap "lo"
#guard Translation.phargmax.resolve (19 / 10) named (0 : Nat) 0 = .snap "hi"
#guard Translation.exact.resolve 1 named (42 : Nat) 0 = .snap "mid"
#guard Translation.exact.resolve (1 / 2) named (42 : Nat) 0 = .snap "lo"
#guard Translation.exact.resolve (7 / 10) named (42 : Nat) 0 = .free 42
#guard Translation.exact.resolve 5 named (42 : Nat) 0 = .free 42
#guard (named.exact (26 / 25)).map (·.val) = some 1 ∧ (named.exact (6 / 5)).isNone

-- Size::translate under pluribus: opens tie low, clamp at both ends; a 60% bet snaps to half pot
#guard Size.translate .pluribus 7 0 .pref 0 .snap 0 = .snap (.bbs 1)
#guard Size.translate .pluribus 1 0 .pref 0 .snap 0 = .snap (.bbs 0)
#guard Size.translate .pluribus 20 0 .pref 0 .snap 0 = .snap (.bbs 3)
#guard Size.translate .pluribus 60 100 .flop 0 .snap 0 = .snap (.spr 2)
-- harmonic: half pot exactly when the draw falls under the Ganzfried-Sandholm chance
#guard let p : ℚ := (1 - 3 / 5) * (1 + 1 / 2) / ((1 - 1 / 2) * (1 + 3 / 5))
  Size.translate .pluribus 60 100 .flop 0 .harmonic (p - 1 / 1000) = .snap (.spr 2) ∧
  Size.translate .pluribus 60 100 .flop 0 .harmonic p = .snap (.spr 5)
#guard Odds.pool 5 = ⟨1, 1⟩

-- Game::translate: snap matches edgify on raises; other actions pass through
#guard [4, 6, 8, 10, 16].all fun chips =>
  Game.root.translate .pluribus (.raise chips) 0 .snap 0 = .snap (Game.root.edgify .pluribus 0 (.raise chips))
#guard Game.root.translate .pluribus .fold 0 .snap 0 = .snap .fold
#guard Game.root.translate .pluribus .check 0 .phargmax 0 = .snap .check
#guard Game.root.translate .pluribus (.call 1) 0 .harmonic 0 = .snap .call
