import Nlhe.Cards.Hole
import Nlhe.Evaluation.Strength
import Nlhe.Cards.Hand.AtLeast
import Nlhe.Cards.Hand.Ranks

namespace Nlhe

/-! Hand strength, searched strongest category first. -/

namespace Evaluator

/-- A-2-3-4-5. -/
def
  wheel
  :
    Nat
  :=
    0b1000000001111

/-- Highest rank, other than `skip`, held at least `n` times. -/
def
  oak
    (h    : Hand)
    (n    : Nat)
    (skip : Option Rank := none)
  :
    Option Rank
  :=
    Rank.all.toList.reverse.find? fun r => some r != skip && h.count r ≥ n

/-- The ranks other than `skip`, as a 13-bit word. -/
private def
  skipMask
  :
    Option Rank → UInt16
  | none => 0x1FFF
  | some s => (0x1FFF : UInt16) ^^^ ((1 : UInt16) <<< s.toFin.val.toUInt16)

private theorem
  testBit_skipMask
    (skip : Option Rank)
    (r    : Rank)
  :
    (skipMask skip).toNat.testBit r.toFin = (some r != skip)
  :=
    by
    cases skip with
    | none =>
      revert r
      decide
    | some s =>
      revert r s
      decide

/-- `oak` as the top bit of the rank-count mask, the skipped rank cleared. -/
private def
  oakBits
    (h    : Hand)
    (n    : Nat)
    (skip : Option Rank)
  :
    Option Rank
  :=
    Rank.ofMask? (h.atLeast n &&& skipMask skip).toNat

@[csimp]
theorem
  oak_eq_oakBits
  :
    @oak = @oakBits
  :=
    by
    funext h n skip
    rw [oak, oakBits, Rank.ofMask?]
    congr 1
    funext r
    rw [
      UInt16.toNat_and,
      Nat.testBit_and,
      Hand.testBit_atLeast,
      testBit_skipMask,
      Bool.and_comm
    ]

/-- The suit holding five or more cards. -/
def
  flushSuit
    (h : Hand)
  :
    Option Suit
  :=
    Suit.all.toList.find? fun suit => (h.of suit).size ≥ 5

/-- Top rank of the best five-card run in a rank mask; the wheel tops out at the five. -/
def
  run
    (ranks : Nat)
  :
    Option Rank
  :=
    let bits := ranks &&& (ranks <<< 1) &&& (ranks <<< 2) &&& (ranks <<< 3) &&& (ranks <<< 4)
    if bits &&& 0b1111111111111 ≠ 0 then Rank.ofMask? bits
    else if wheel &&& ranks = wheel then some .five
    else none

/-- Only the thirteen rank bits of a mask are read. -/
theorem
  ofMask?_congr
    {m    : Nat}
    {m'   : Nat}
    (same : ∀ i < 13, m.testBit i = m'.testBit i)
  :
    Rank.ofMask? m = Rank.ofMask? m'
  :=
    by
    unfold Rank.ofMask?
    congr 1
    funext r
    exact same _ r.toFin.isLt

/-- `run` on a sixteen-bit word. -/
private def
  runBits
    (ranks : Nat)
  :
    Option Rank
  :=
    let r := ranks.toUInt16
    let bits := r &&& (r <<< 1) &&& (r <<< 2) &&& (r <<< 3) &&& (r <<< 4) &&& 0x1FFF
    if bits != 0 then Rank.ofMask? bits.toNat
    else if (0x100F : UInt16) &&& r == 0x100F then some .five
    else none

@[csimp]
theorem
  run_eq_runBits
  :
    @run = @runBits
  :=
    by
    funext ranks
    have low :
        ∀ i, ranks.toUInt16.toNat.testBit i = (decide (i < 16) && ranks.testBit i) := fun i => by
      rw [Nat.toUInt16_eq, UInt16.toNat_ofNat', Nat.testBit_mod_two_pow]
    have shifted :
        ∀ (k : UInt16) i, k.toNat < 16 → (ranks.toUInt16 <<< k).toNat.testBit i =
          (decide (i < 16) && decide (k.toNat ≤ i) && ranks.testBit (i - k.toNat)) := fun k i small => by
      rw [
        UInt16.toNat_shiftLeft,
        Nat.testBit_mod_two_pow,
        Nat.testBit_shiftLeft,
        low,
        Nat.mod_eq_of_lt small
      ]
      by_cases hi : i < 16
      · have : i - k.toNat < 16 := by omega
        simp [hi, this]
      · simp [hi]
    have bits :
        (ranks &&& ranks <<< 1 &&& ranks <<< 2 &&& ranks <<< 3 &&& ranks <<< 4) &&& 0b1111111111111
          = (ranks.toUInt16 &&& ranks.toUInt16 <<< 1 &&& ranks.toUInt16 <<< 2 &&& ranks.toUInt16 <<< 3 &&&
          ranks.toUInt16 <<< 4 &&& 0x1FFF).toNat := by
      apply Nat.eq_of_testBit_eq
      intro i
      have mask : (0b1111111111111 : Nat).testBit i = decide (i < 13) := by
        rw [show (0b1111111111111 : Nat) = 2 ^ 13 - 1 from rfl, Nat.testBit_two_pow_sub_one]
      simp only [
        UInt16.toNat_and,
        Nat.testBit_and,
        Nat.testBit_shiftLeft,
        mask,
        low,
        show (0x1FFF : UInt16).toNat = 0b1111111111111 from rfl,
        shifted 1 i (by decide),
        shifted 2 i (by decide),
        shifted 3 i (by decide),
        shifted 4 i (by decide)
      ]
      have one : (1 : UInt16).toNat = 1 := rfl
      have two : (2 : UInt16).toNat = 2 := rfl
      have three : (3 : UInt16).toNat = 3 := rfl
      have four : (4 : UInt16).toNat = 4 := rfl
      by_cases small : i < 13
      · have : i < 16 := by omega
        simp [
          small,
          this,
          one,
          two,
          three,
          four,
          Bool.and_assoc
        ]
      · simp [small]
    have wheels :
        (wheel &&& ranks = wheel)
          ↔ ((0x100F : UInt16) &&& ranks.toUInt16 == 0x100F) = true := by
      have lower : wheel &&& ranks = ((0x100F : UInt16) &&& ranks.toUInt16).toNat := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [
          UInt16.toNat_and,
          Nat.testBit_and,
          Nat.testBit_and,
          low,
          show (0x100F : UInt16).toNat = wheel from rfl
        ]
        by_cases small : i < 16
        · simp [small]
        · have : wheel.testBit i = false := Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (by decide)
            (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt small)))
          simp [this]
      rw [lower, beq_iff_eq, ← UInt16.toNat_inj]
      rfl
    unfold run runBits
    dsimp only
    generalize ranks &&& ranks <<< 1 &&& ranks <<< 2 &&& ranks <<< 3 &&& ranks <<< 4 = whole at bits ⊢
    generalize ranks.toUInt16 &&& ranks.toUInt16 <<< 1 &&& ranks.toUInt16 <<< 2 &&& ranks.toUInt16 <<< 3 &&&
      ranks.toUInt16 <<< 4 &&& 0x1FFF = word at bits ⊢
    have masked : Rank.ofMask? whole = Rank.ofMask? (whole &&& 0b1111111111111) := ofMask?_congr fun i lt => by
      rw [
        Nat.testBit_and,
        show (0b1111111111111 : Nat) = 2 ^ 13 - 1 from rfl,
        Nat.testBit_two_pow_sub_one,
        decide_eq_true lt,
        Bool.and_true
      ]
    rw [masked, bits]
    by_cases zero : word = 0
    · simp only [
        zero,
        UInt16.toNat_zero,
        ne_eq,
        not_true_eq_false,
        ite_false,
        bne_self_eq_false,
        Bool.false_eq_true,
        wheels
      ]
    · have : word.toNat ≠ 0 := fun eq => zero (UInt16.toNat_inj.mp (eq.trans UInt16.toNat_zero.symm))
      simp [zero, this]

def
  straightFlush
    (h : Hand)
  :
    Option Ranking
  :=
    do
      let suit ← flushSuit h
      let top ← run (h.of suit).ranks.toNat
      pure (.straightFlush top)

def
  fourOAK
    (h : Hand)
  :
    Option Ranking
  :=
    (oak h 4).map .fourOAK

def
  fullHouse
    (h : Hand)
  :
    Option Ranking
  :=
    do
      let trips ← oak h 3
      let pair ← oak h 2 (some trips)
      pure (.fullHouse trips pair)

def
  flush
    (h : Hand)
  :
    Option Ranking
  :=
    do
      let suit ← flushSuit h
      let hi ← Rank.ofMask? (h.of suit).ranks.toNat
      pure (.flush hi)

def
  straight
    (h : Hand)
  :
    Option Ranking
  :=
    (run h.ranks.toNat).map .straight

def
  threeOAK
    (h : Hand)
  :
    Option Ranking
  :=
    (oak h 3).map .threeOAK

/-- Two pair, or the one pair it degrades to. -/
def
  pairs
    (h : Hand)
  :
    Option Ranking
  :=
    (oak h 2).map fun hi =>
      match oak h 2 (some hi) with
      | some lo => .twoPair hi lo
      | none => .onePair hi

def
  highCard
    (h : Hand)
  :
    Option Ranking
  :=
    (oak h 1).map .highCard

/-- The best category in the hand. Only the empty hand has none. -/
def
  ranking?
    (h : Hand)
  :
    Option Ranking
  :=
    straightFlush h <|> fourOAK h <|> fullHouse h <|> flush h <|> straight h <|> threeOAK h <|> pairs h
      <|> highCard h

/-- Keeps the `n` highest bits of a rank mask. -/
def
  highest
    (mask : Nat)
    (n    : Nat)
  :
    Nat
  :=
    ((Rank.all.toList.reverse.filter fun r => mask.testBit r.toFin.val).take n).foldl (fun m r => m ||| r.bit) 0

/-- Ranks that may serve as kickers. A flush draws its kickers from the flush suit alone, or an
off-suit card could outrank a card that is in the flush. -/
def
  eligible
    (h     : Hand)
    (value : Ranking)
  :
    Nat
  :=
    let pool :=
      match value with
      | .flush _ => ((flushSuit h).map fun suit => (h.of suit).ranks.toNat).getD 0
      | _ => h.ranks.toNat
    pool &&& (0b1111111111111 ^^^ value.used)

/-- Walks the ranks high to low on a machine word, keeping the first `n` held. -/
private def
  highestGo
    (mask : UInt16)
  :
    List Rank → Nat → UInt16 → UInt16
  | [], _, acc => acc
  | r :: rest, n, acc =>
    match n with
    | 0 => acc
    | n + 1 =>
      let b : UInt16 := 1 <<< r.toFin.val.toUInt16
      if mask &&& b != 0 then highestGo mask rest n (acc ||| b) else highestGo mask rest (n + 1) acc

private theorem
  bit_toNat
    (r : Rank)
  :
    ((1 : UInt16) <<< r.toFin.val.toUInt16).toNat = r.bit
  :=
    by
    revert r
    decide

private theorem
  highestGo_eq
    (mask : UInt16)
    (l    : List Rank)
    (n    : Nat)
    (acc  : UInt16)
  :
    (highestGo mask l n acc).toNat =
      ((l.filter fun r => mask.toNat.testBit r.toFin.val).take n).foldl (fun m r => m ||| r.bit) acc.toNat
  :=
    by
    induction l generalizing n acc with
    | nil => cases n <;> rfl
    | cons r rest ih =>
      cases n with
      | zero => simp [highestGo]
      | succ n =>
        have held :
            (mask &&& 1 <<< r.toFin.val.toUInt16 != 0)
              = mask.toNat.testBit r.toFin.val := by
          have := Hand.and_two_pow_eq_zero mask.toNat r.toFin.val
          rw [
            ← Nat.one_shiftLeft,
            ← Rank.bit,
            ← bit_toNat,
            ← UInt16.toNat_and,
            ← UInt16.toNat_zero,
            UInt16.toNat_inj
          ] at this
          cases on : mask.toNat.testBit r.toFin.val <;> simp_all
        by_cases on : mask.toNat.testBit r.toFin.val
        · simp only [
            highestGo,
            held,
            on,
            ite_true,
            ih,
            List.filter_cons,
            List.take_succ_cons,
            List.foldl_cons,
            UInt16.toNat_or,
            bit_toNat
          ]
        · simp only [
            highestGo,
            held,
            on,
            ih,
            List.filter_cons,
            Bool.false_eq_true,
            ite_false
          ]

private def
  highestBits
    (mask : Nat)
    (n    : Nat)
  :
    Nat
  :=
    (highestGo mask.toUInt16 Rank.all.toList.reverse n 0).toNat

theorem
  highest_eq_highestBits
  :
    @highest = @highestBits
  :=
    by
    funext mask n
    have low :
        ∀ r : Rank, mask.toUInt16.toNat.testBit r.toFin.val = mask.testBit r.toFin.val := fun r => by
      rw [
        Nat.toUInt16_eq,
        UInt16.toNat_ofNat',
        Nat.testBit_mod_two_pow,
        decide_eq_true (Nat.lt_trans r.toFin.isLt (by decide)),
        Bool.true_and
      ]
    simp only [
      highest,
      highestBits,
      highestGo_eq,
      low,
      UInt16.toNat_zero
    ]

/-- `highest` of every 13-bit mask for one to four kickers, built once at startup. -/
private def
  highestTable
  :
    Array Nat
  :=
    Array.ofFn (n := 4 * 8192) fun i => highestBits (i.val % 8192) (i.val / 8192 + 1)

private theorem
  size_highestTable
  :
    highestTable.size = 4 * 8192
  :=
    Array.size_ofFn

private theorem
  getElem_highestTable
    (i  : Nat)
    (lt : i < highestTable.size)
  :
    highestTable[i] = highestBits (i % 8192) (i / 8192 + 1)
  :=
    Array.getElem_ofFn ..

/-- `highest` by one lookup where the table covers it. -/
private def
  highestTab
    (mask : Nat)
    (n    : Nat)
  :
    Nat
  :=
    if small : mask < 8192 ∧ 1 ≤ n ∧ n ≤ 4 then
      highestTable[(n - 1) * 8192 + mask]'(by
        rw [size_highestTable]
        omega)
    else highestBits mask n

@[csimp]
theorem
  highest_eq_highestTab
  :
    @highest = @highestTab
  :=
    by
    rw [highest_eq_highestBits]
    funext mask n
    unfold highestTab
    split
    · next small =>
      rw [getElem_highestTable]
      congr 1 <;> omega
    · rfl

/-- `Ranking.used` on a sixteen-bit word. -/
private def
  usedBits
  :
    Ranking → UInt16
  | .twoPair hi lo => 1 <<< hi.toFin.val.toUInt16 ||| 1 <<< lo.toFin.val.toUInt16
  | .highCard r | .onePair r | .fourOAK r | .threeOAK r | .flush r => 1 <<< r.toFin.val.toUInt16
  | _ => 0

private theorem
  usedBits_toNat
    (value : Ranking)
  :
    (usedBits value).toNat = value.used
  :=
    by
    cases value <;> simp only [usedBits, Ranking.used, UInt16.toNat_or, bit_toNat] <;> rfl

/-- `eligible` on a sixteen-bit word. -/
private def
  eligibleBits
    (h     : Hand)
    (value : Ranking)
  :
    Nat
  :=
    let pool : UInt16 :=
      match value with
      | .flush _ => ((flushSuit h).map fun suit => (h.of suit).ranks).getD 0
      | _ => h.ranks
    (pool &&& (0x1FFF ^^^ usedBits value)).toNat

@[csimp]
theorem
  eligible_eq_eligibleBits
  :
    @eligible = @eligibleBits
  :=
    by
    funext h value
    have pool :
        ∀ x : UInt16,
          (x &&& (0x1FFF ^^^ usedBits value)).toNat = x.toNat &&& (0b1111111111111 ^^^ value.used) := fun x => by
      rw [UInt16.toNat_and, UInt16.toNat_xor, usedBits_toNat]
      rfl
    unfold eligible eligibleBits
    cases value <;> simp only [pool]
    cases flushSuit h <;> rfl

def
  kickers
    (h     : Hand)
    (value : Ranking)
  :
    Kickers
  :=
    match value.nKickers with
    | 0 => .empty
    | n => .ofNat (highest (eligible h value) n)

end Evaluator

/-- Evaluates a hand. Only the empty hand has no strength. -/
def
  Strength.of?
    (h : Hand)
  :
    Option Strength
  :=
    (Evaluator.ranking? h).map fun value => .mk value (Evaluator.kickers h value)

namespace Evaluator

/-- A hand holding a card has a high card. -/
theorem
  isSome_highCard
    {h    : Hand}
    (held : h.size ≠ 0)
  :
    (highCard h).isSome
  :=
    by
    obtain ⟨c, mem⟩ := Finset.card_ne_zero.mp held
    rw [highCard, Option.isSome_map, oak, List.find?_isSome]
    refine ⟨c.rank, by cases c.rank <;> decide, ?_⟩
    simp only [decide_eq_true_eq, Bool.and_eq_true]
    refine ⟨by simp, ?_⟩
    rw [Hand.count_eq]
    exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨mem, rfl⟩⟩

theorem
  isSome_ranking?
    {h    : Hand}
    (held : h.size ≠ 0)
  :
    (ranking? h).isSome
  :=
    by
    have last : ∀ a b : Option Ranking, b.isSome → (a <|> b).isSome := fun a b some => by
      cases a <;> simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse, some]
    unfold ranking?
    repeat apply last
    exact isSome_highCard held

end Evaluator

/-- Evaluates a hand that holds a card. -/
def
  Strength.of
    (h    : Hand)
    (held : h.size ≠ 0)
  :
    Strength
  :=
    let value := (Evaluator.ranking? h).get (Evaluator.isSome_ranking? held)
    .mk value (Evaluator.kickers h value)

theorem
  Strength.of?_eq
    {h    : Hand}
    (held : h.size ≠ 0)
  :
    Strength.of? h = some (Strength.of h held)
  :=
    by
    obtain ⟨v, eq⟩ := Option.isSome_iff_exists.mp (Evaluator.isSome_ranking? held)
    simp [Strength.of?, Strength.of, eq]

/-! ### The key without the ranking

`Strength.of` builds a `Ranking` and options on the way to one word. `keyNat` computes that word
from the rank-count masks alone, branch for branch with `ranking?`. -/

namespace Evaluator

/-- `oak`'s mask: the ranks held at least `n` times, `skip` cleared. -/
private def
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
private def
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
private def
  kick
    (pool : Nat)
    (used : Nat)
    (n    : Nat)
  :
    Nat
  :=
    highest (pool &&& (0b1111111111111 ^^^ used)) n % 8192

/-- Below a flush: straight, trips, pairs, high card. -/
private def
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
private def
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

private theorem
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

/-! The same key on machine words: masks in `UInt16`, the key in `UInt32`, no options. -/

private theorem
  toNat_eq_zero
    {x : UInt16}
  :
    x.toNat = 0 ↔ x = 0
  :=
    ⟨fun e => UInt16.toNat_inj.mp (e.trans UInt16.toNat_zero.symm), fun e => e ▸ rfl⟩

private theorem
  masked_lt
    (x   : UInt16)
    (y   : UInt16)
    (lt  : x.toNat < 8192)
  :
    (x &&& y).toNat < 8192
  :=
    by
    rw [UInt16.toNat_and]
    exact Nat.lt_of_le_of_lt Nat.and_le_left lt

private theorem
  log2_lt
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    m.log2.toNat < 13
  :=
    by
    change m.toNat.log2 < 13
    rcases Nat.eq_zero_or_pos m.toNat with zero | pos
    · rw [zero]
      decide
    · exact (Nat.log2_lt (Nat.pos_iff_ne_zero.mp pos)).mpr lt

private theorem
  toFin_ofTop
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    (Rank.ofTop m.toNat).toFin.val = m.log2.toNat
  :=
    Rank.toFin_ofTop lt

private theorem
  toUInt16_ofTop
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    (Rank.ofTop m.toNat).toFin.val.toUInt16 = m.log2
  :=
    by
    rw [toFin_ofTop lt, Nat.toUInt16_eq, UInt16.ofNat_toNat]

private theorem
  bit_ofTop
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    (Rank.ofTop m.toNat).bit = ((1 : UInt16) <<< m.log2).toNat
  :=
    by
    rw [← bit_toNat, toUInt16_ofTop lt]

private theorem
  oakMask_none
    (h : Hand)
    (n : Nat)
  :
    oakMask h n none = (h.atLeast n &&& 0x1FFF).toNat
  :=
    rfl

private theorem
  oakMask_ofTop
    (h  : Hand)
    (n  : Nat)
    {m  : UInt16}
    (lt : m.toNat < 8192)
  :
    oakMask h n (some (Rank.ofTop m.toNat)) = (h.atLeast n &&& (0x1FFF ^^^ (1 : UInt16) <<< m.log2)).toNat
  :=
    by
    rw [oakMask, skipMask, toUInt16_ofTop lt]

/-- `run` on a word: one past the top rank of the best straight, zero for none. -/
private def
  runW
    (r : UInt16)
  :
    UInt16
  :=
    let bits := r &&& r <<< 1 &&& r <<< 2 &&& r <<< 3 &&& r <<< 4 &&& 0x1FFF
    if bits != 0 then bits.log2 + 1
    else if (0x100F : UInt16) &&& r == 0x100F then 4
    else 0

private theorem
  run_runW
    (r : UInt16)
  :
    match run r.toNat with
    | none => runW r = 0
    | some top => (runW r).toNat = top.toFin.val + 1
  :=
    by
    rw [run_eq_runBits]
    unfold runBits runW
    simp only [UInt16.ofNat_toNat, Nat.toUInt16_eq]
    generalize hb : r &&& r <<< 1 &&& r <<< 2 &&& r <<< 3 &&& r <<< 4 &&& 0x1FFF = bits
    have lt : bits.toNat < 8192 := by
      rw [← hb, UInt16.toNat_and]
      exact Nat.lt_of_le_of_lt Nat.and_le_right (by decide)
    by_cases zero : bits = 0
    · simp only [zero, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      split <;> simp_all
      obtain ⟨_, rfl⟩ := ‹_ ∧ Rank.five = _›
      rfl
    · have pos : bits.toNat % 8192 ≠ 0 := by rwa [Nat.mod_eq_of_lt lt, Ne, toNat_eq_zero]
      simp only [
        bne_iff_ne,
        ne_eq,
        zero,
        not_false_eq_true,
        ↓reduceIte,
        Rank.ofMask?_eq_ite,
        pos
      ]
      rw [
        Nat.mod_eq_of_lt lt,
        toFin_ofTop lt,
        UInt16.toNat_add,
        show (1 : UInt16).toNat = 1 from rfl,
        Nat.mod_eq_of_lt (by
          have := log2_lt lt
          omega)
      ]

/-- The key from its category, ranks and kickers. -/
@[inline]
private def
  encW
    (cat : UInt32)
    (a   : UInt32)
    (b   : UInt32)
    (k   : UInt32)
  :
    UInt32
  :=
    (cat * 169 + a * 13 + b) * 8192 + k

private theorem
  toNat_encW
    (cat       : UInt32)
    (a         : UInt32)
    (b         : UInt32)
    (k         : UInt32)
    (c8        : cat.toNat ≤ 8)
    (a13       : a.toNat < 13)
    (b13       : b.toNat < 13)
    (small     : k.toNat < 8192)
  :
    (encW cat a b k).toNat = enc cat.toNat a.toNat b.toNat k.toNat
  :=
    by
    unfold encW enc
    simp only [UInt32.toNat_add, UInt32.toNat_mul, UInt32.reduceToNat]
    have : (cat.toNat * 169 + a.toNat * 13 + b.toNat) * 8192 + k.toNat < 2 ^ 32 := by
      have : cat.toNat * 169 + a.toNat * 13 + b.toNat ≤ 8 * 169 + 12 * 13 + 12 := by omega
      omega
    omega

/-- The kickers as a word. -/
@[inline]
private def
  kickW
    (pool      : UInt16)
    (used      : UInt16)
    (n         : Nat)
  :
    UInt32
  :=
    (highest (pool &&& (0x1FFF ^^^ used)).toNat n % 8192).toUInt32

private theorem
  toNat_kickW
    (pool      : UInt16)
    (used      : UInt16)
    (n         : Nat)
  :
    (kickW pool used n).toNat = kick pool.toNat used.toNat n
  :=
    by
    rw [
      kickW,
      kick,
      Nat.toUInt32_eq,
      UInt32.toNat_ofNat',
      Nat.mod_eq_of_lt (Nat.lt_trans (Nat.mod_lt _ (by decide)) (by decide)),
      UInt16.toNat_and,
      UInt16.toNat_xor
    ]
    rfl

/-- The ranks of the flush suit, zero for none. -/
private def
  flushW
    (h : Hand)
  :
    UInt16
  :=
    if 5 ≤ (h.of .c).size then (h.of .c).ranks else if 5 ≤ (h.of .d).size then (h.of .d).ranks
    else if 5 ≤ (h.of .h).size then (h.of .h).ranks else if 5 ≤ (h.of .s).size then (h.of .s).ranks else 0

private theorem
  toNat_flushW
    (h : Hand)
  :
    (flushW h).toNat = ((flushSuit h).map fun u => (h.of u).ranks.toNat).getD 0
  :=
    by
    unfold flushW flushSuit
    rw [show Suit.all.toList = [.c, .d, .h, .s] from rfl]
    simp only [List.find?_cons, List.find?_nil]
    split_ifs <;> simp [*]

/-- `keyLow` on words. -/
private def
  keyLowW
    (h : Hand)
  :
    UInt32
  :=
    let r1 := h.ranks
    let s := runW r1
    if s ≠ 0 then encW 4 (s - 1).toUInt32 0 0 else
    let t := h.atLeast 3 &&& 0x1FFF
    if t ≠ 0 then encW 3 t.log2.toUInt32 0 (kickW r1 (1 <<< t.log2) 2) else
    let p := h.atLeast 2 &&& 0x1FFF
    if p ≠ 0 then
      let lo := h.atLeast 2 &&& ((0x1FFF : UInt16) ^^^ (1 : UInt16) <<< p.log2)
      if lo ≠ 0 then
        encW 2 p.log2.toUInt32 lo.log2.toUInt32 (kickW r1 ((1 : UInt16) <<< p.log2 ||| (1 : UInt16) <<< lo.log2) 1)
      else encW 1 p.log2.toUInt32 0 (kickW r1 (1 <<< p.log2) 3)
    else
    let c := h.atLeast 1 &&& 0x1FFF
    if c ≠ 0 then encW 0 c.log2.toUInt32 0 (kickW r1 (1 <<< c.log2) 4) else 0

/-- `keyNat` on words. -/
private def
  keyWord
    (h : Hand)
  :
    UInt32
  :=
    let f := flushW h
    let sf := runW f
    if sf ≠ 0 then encW 8 (sf - 1).toUInt32 0 0 else
    let q := h.atLeast 4 &&& 0x1FFF
    if q ≠ 0 then encW 7 q.log2.toUInt32 0 (kickW h.ranks (1 <<< q.log2) 1) else
    let t := h.atLeast 3 &&& 0x1FFF
    let fp := h.atLeast 2 &&& ((0x1FFF : UInt16) ^^^ (1 : UInt16) <<< t.log2)
    if t ≠ 0 ∧ fp ≠ 0 then encW 6 t.log2.toUInt32 fp.log2.toUInt32 0 else
    if f = 0 then keyLowW h
    else encW 5 f.log2.toUInt32 0 (kickW f (1 <<< f.log2) 4)

private theorem
  kick_lt
    (pool : Nat)
    (used : Nat)
    (n    : Nat)
  :
    kick pool used n < 8192
  :=
    Nat.mod_lt _ (by decide)

private theorem
  run_some
    {r   : UInt16}
    {top : Rank}
    (eq  : run r.toNat = some top)
  :
    ((runW r - 1).toUInt32).toNat = top.toFin.val ∧ runW r ≠ 0
  :=
    by
    have := run_runW r
    rw [eq] at this
    refine ⟨?_, fun zero => by
      rw [zero] at this
      simp at this⟩
    rw [
      UInt16.toNat_toUInt32,
      UInt16.toNat_sub_of_le _ _ (by
        rw [UInt16.le_iff_toNat_le]
        simp [this]),
      this
    ]
    rfl

private theorem
  toNat_keyLowW
    (h : Hand)
  :
    (keyLowW h).toNat = keyLow h
  :=
    by
    have l1 := masked_lt (h.atLeast 1) 0x1FFF (h.atLeast_lt 1)
    have l2 := masked_lt (h.atLeast 2) 0x1FFF (h.atLeast_lt 2)
    have l3 := masked_lt (h.atLeast 3) 0x1FFF (h.atLeast_lt 3)
    have l4 := masked_lt (h.atLeast 2) ((0x1FFF : UInt16) ^^^ (1 : UInt16) <<< (h.atLeast 2 &&& 0x1FFF).log2)
      (h.atLeast_lt 2)
    have b1 := log2_lt l1
    have b2 := log2_lt l2
    have b3 := log2_lt l3
    have b4 := log2_lt l4
    unfold keyLowW keyLow
    rcases hr : run h.ranks.toNat with _ | top
    · have zero : runW h.ranks = 0 := by
        have := run_runW h.ranks
        rwa [hr] at this
      simp only [
        zero,
        ne_eq,
        not_true_eq_false,
        ↓reduceIte,
        oakMask_none
      ]
      simp only [oakMask_ofTop h 2 l2, toNat_eq_zero]
      split_ifs
      all_goals simp only [
        UInt16.toNat_toUInt32,
        toNat_kickW,
        toFin_ofTop l1,
        toFin_ofTop l2,
        toFin_ofTop l3,
        toFin_ofTop l4,
        bit_ofTop l1,
        bit_ofTop l2,
        bit_ofTop l3,
        bit_ofTop l4,
        UInt16.toNat_or,
        encW,
        enc,
        kick,
        UInt32.toNat_add,
        UInt32.toNat_mul,
        UInt32.reduceToNat
      ]
      all_goals omega
    · obtain ⟨val, nonzero⟩ := run_some hr
      simp only [nonzero, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [
        toNat_encW _ _ _ _ (by decide) (by
          rw [val]
          exact top.toFin.isLt) (by decide) (by decide),
        val
      ]
      rfl

private theorem
  flushW_lt
    (h : Hand)
  :
    (flushW h).toNat < 8192
  :=
    by
    unfold flushW
    split_ifs <;> first | exact Hand.ranks_lt _ | decide

private theorem
  toNat_keyWord
    (h : Hand)
  :
    (keyWord h).toNat = keyNat h
  :=
    by
    have l2 := masked_lt (h.atLeast 2) 0x1FFF (h.atLeast_lt 2)
    have l3 := masked_lt (h.atLeast 3) 0x1FFF (h.atLeast_lt 3)
    have l4 := masked_lt (h.atLeast 4) 0x1FFF (h.atLeast_lt 4)
    have l5 := masked_lt (h.atLeast 2) ((0x1FFF : UInt16) ^^^ (1 : UInt16) <<< (h.atLeast 3 &&& 0x1FFF).log2)
      (h.atLeast_lt 2)
    have lf := flushW_lt h
    have b3 := log2_lt l3
    have b4 := log2_lt l4
    have b5 := log2_lt l5
    have bf := log2_lt lf
    unfold keyWord keyNat
    rw [← toNat_flushW]
    dsimp only
    rcases hr : run (flushW h).toNat with _ | top
    · have zero : runW (flushW h) = 0 := by
        have := run_runW (flushW h)
        rwa [hr] at this
      simp only [
        zero,
        ne_eq,
        not_true_eq_false,
        ↓reduceIte,
        oakMask_none,
        Nat.mod_eq_of_lt lf
      ]
      simp only [oakMask_ofTop h 2 l3, toNat_eq_zero]
      split_ifs
      all_goals simp only [
        UInt16.toNat_toUInt32,
        toNat_kickW,
        toFin_ofTop l3,
        toFin_ofTop l4,
        toFin_ofTop l5,
        toFin_ofTop lf,
        bit_ofTop l4,
        bit_ofTop lf,
        encW,
        enc,
        kick,
        UInt32.toNat_add,
        UInt32.toNat_mul,
        UInt32.reduceToNat,
        toNat_keyLowW
      ]
      all_goals omega
    · obtain ⟨val, nonzero⟩ := run_some hr
      simp only [nonzero, ne_eq, not_false_eq_true, ↓reduceIte]
      rw [
        toNat_encW _ _ _ _ (by decide) (by
          rw [val]
          exact top.toFin.isLt) (by decide) (by decide),
        val
      ]
      rfl

theorem
  key_of
    (h    : Hand)
    (held : h.size ≠ 0)
  :
    (Strength.of h held).key = keyNat h
  :=
    by
    obtain ⟨v, eq⟩ := Option.isSome_iff_exists.mp (isSome_ranking? held)
    rw [← key_eq h v eq]
    simp [Strength.of, eq]

/-- `Strength.of` straight to its key. -/
private def
  ofKeyNat
    (h    : Hand)
    (held : h.size ≠ 0)
  :
    Strength
  :=
    Strength.ofKey (keyWord h).toNat ⟨Strength.of h held, (key_of h held).trans (toNat_keyWord h).symm⟩

@[csimp]
theorem
  of_eq_ofKeyNat
  :
    @Strength.of = @ofKeyNat
  :=
    by
    funext h held
    exact Strength.key_injective (by rw [ofKeyNat, Strength.key_ofKey, key_of, toNat_keyWord])

theorem
  ranking?_empty
  :
    ranking? Hand.empty = none
  :=
    by
    decide

/-- `Strength.of?` through `Strength.of`. -/
private def
  ofKeyNat?
    (h : Hand)
  :
    Option Strength
  :=
    if held : h.size ≠ 0 then some (Strength.of h held) else none

@[csimp]
theorem
  of?_eq_ofKeyNat?
  :
    @Strength.of? = @ofKeyNat?
  :=
    by
    funext h
    unfold ofKeyNat?
    split
    · next held => exact Strength.of?_eq held
    · next empty =>
      have : h = Hand.empty := Hand.toFinset_injective
        (by
          rw [Hand.toFinset_empty]
          exact Finset.card_eq_zero.mp (Decidable.not_not.mp empty))
      rw [this, Strength.of?, ranking?_empty]
      rfl

end Evaluator

namespace Evaluator

private theorem
  keyWord_empty
  :
    keyWord Hand.empty = 0
  :=
    by
    decide

/-- Evaluates any hand on words, the empty one to the lowest strength. -/
def
  eval
    (h : Hand)
  :
    Strength
  :=
    Strength.ofKey (keyWord h).toNat (if held : h.size ≠ 0 then ⟨_, (key_of h held).trans (toNat_keyWord h).symm⟩
      else ⟨Strength.mk default .empty, by
        have empty : h = Hand.empty := Hand.toFinset_injective
          (by
            rw [Hand.toFinset_empty]
            exact Finset.card_eq_zero.mp (Decidable.not_not.mp held))
        rw [empty, keyWord_empty]
        rfl⟩)

theorem
  of_eq_eval
    (h    : Hand)
    (held : h.size ≠ 0)
  :
    Strength.of h held = eval h
  :=
    Strength.key_injective (by rw [eval, Strength.key_ofKey, key_of, toNat_keyWord])

end Evaluator

/-- A hole and a board: what every showdown evaluates. -/
def
  Strength.ofHole
    (hole  : Hole)
    (board : Hand)
  :
    Strength
  :=
    .of (hole.toHand.union board) fun empty => by
      have : hole.toHand.toFinset ⊆ (hole.toHand.union board).toFinset := by
        rw [Hand.toFinset_union]
        exact Finset.subset_union_left
      have := Finset.card_le_card this
      rw [← Hand.size, ← Hand.size, hole.size_toHand, empty] at this
      omega

theorem
  Strength.ofHole_eq_eval
    (hole  : Hole)
    (board : Hand)
  :
    Strength.ofHole hole board = Evaluator.eval (hole.toHand.union board)
  :=
    Evaluator.of_eq_eval _ _

end Nlhe
