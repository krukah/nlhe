import Nlhe.Evaluation.Evaluator.Strength
import Nlhe.Evaluation.Evaluator.Oak

namespace Nlhe

namespace Evaluator

/-- `oak`'s mask: the ranks held at least `n` times, `skip` cleared. -/
def
  oakMask
    (h    : Hand)
    (n    : Nat)
    (skip : Option Rank)
  :
    Nat
  :=
    (h.atLeast n &&& skipMask skip).toNat

private theorem
  oakMask_lt
    (h    : Hand)
    (n    : Nat)
    (skip : Option Rank)
  :
    oakMask h n skip < 8192
  :=
    by
    rw [oakMask, UInt16.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left (h.atLeast_lt n)

private theorem
  oak_eq_ite
    (h    : Hand)
    (n    : Nat)
    (skip : Option Rank)
  :
    oak h n skip = if oakMask h n skip = 0 then none else some (Rank.ofTop (oakMask h n skip))
  :=
    by
    rw [oak_eq_oakBits]
    unfold oakBits
    rw [
      Rank.ofMask?_eq_ite,
      show (h.atLeast n &&& skipMask skip).toNat = oakMask h n skip from rfl,
      Nat.mod_eq_of_lt (oakMask_lt h n skip)
    ]

/-- A ranking's key from its category and ranks, above its kickers. -/
def
  enc
    (cat  : Nat)
    (a    : Nat)
    (b    : Nat)
    (kick : Nat)
  :
    Nat
  :=
    (cat * 169 + a * 13 + b) * 8192 + kick

/-- The kickers: the `n` highest ranks of the pool, `used` cleared. -/
def
  kick
    (pool : Nat)
    (used : Nat)
    (n    : Nat)
  :
    Nat
  :=
    highest (pool &&& (0b1111111111111 ^^^ used)) n % 8192

/-- Below a flush: straight, trips, pairs, high card. -/
def
  keyLow
    (h : Hand)
  :
    Nat
  :=
    match run h.ranks.toNat with
    | some top => enc 4 top.toFin.val 0 0
    | none =>
      let t := oakMask h 3 none
      if t ≠ 0 then enc 3 (Rank.ofTop t).toFin.val 0 (kick h.ranks.toNat (Rank.ofTop t).bit 2) else
      let p := oakMask h 2 none
      if p ≠ 0 then
        let lo := oakMask h 2 (some (Rank.ofTop p))
        if lo ≠ 0 then
          enc 2 (Rank.ofTop p).toFin.val (Rank.ofTop lo).toFin.val
            (kick h.ranks.toNat ((Rank.ofTop p).bit ||| (Rank.ofTop lo).bit) 1)
        else enc 1 (Rank.ofTop p).toFin.val 0 (kick h.ranks.toNat (Rank.ofTop p).bit 3)
      else
      let c := oakMask h 1 none
      if c ≠ 0 then enc 0 (Rank.ofTop c).toFin.val 0 (kick h.ranks.toNat (Rank.ofTop c).bit 4) else 0

/-- The strength key of a hand, without building its ranking. -/
def
  keyNat
    (h : Hand)
  :
    Nat
  :=
    let f := ((flushSuit h).map fun u => (h.of u).ranks.toNat).getD 0
    match run f with
    | some top => enc 8 top.toFin.val 0 0
    | none =>
      let q := oakMask h 4 none
      if q ≠ 0 then enc 7 (Rank.ofTop q).toFin.val 0 (kick h.ranks.toNat (Rank.ofTop q).bit 1) else
      let t := oakMask h 3 none
      let fp := oakMask h 2 (some (Rank.ofTop t))
      if t ≠ 0 ∧ fp ≠ 0 then enc 6 (Rank.ofTop t).toFin.val (Rank.ofTop fp).toFin.val 0 else
      if f % 8192 = 0 then keyLow h
      else enc 5 (Rank.ofTop (f % 8192)).toFin.val 0 (kick f (Rank.ofTop (f % 8192)).bit 4)

private theorem
  run_zero
  :
    run 0 = none
  :=
    by
    decide

theorem
  key_eq
    (h  : Hand)
    (v  : Ranking)
    (eq : ranking? h = some v)
  :
    v.key * 8192 + (kickers h v).toNat = keyNat h
  :=
    by
    unfold ranking? straightFlush fourOAK fullHouse flush straight threeOAK pairs highCard at eq
    simp only [oak_eq_ite] at eq
    unfold keyNat keyLow
    rcases hf : flushSuit h with _ | u
    all_goals
      simp only [
        hf,
        Option.map_none,
        Option.map_some,
        Option.bind_none,
        Option.bind_some,
        Option.bind_eq_bind,
        Option.orElse_eq_orElse,
        Option.orElse_eq_or,
        Option.none_or
      ] at eq ⊢
    all_goals repeat' split
    all_goals try simp only [ne_eq, Decidable.not_not, not_and] at *
    all_goals by_cases t0 : oakMask h 3 none = 0
    all_goals simp_all [Option.pure_def, Rank.ofMask?_eq_ite, run_zero]
    all_goals subst eq
    all_goals simp [
      Ranking.key,
      enc,
      kick,
      kickers,
      Ranking.nKickers,
      eligible,
      Ranking.used,
      hf,
      Kickers.empty
    ]

end Evaluator
end Nlhe
