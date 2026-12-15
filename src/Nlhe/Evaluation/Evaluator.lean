import Nlhe.Cards.Hole
import Nlhe.Evaluation.Strength

namespace Nlhe

/-! Hand strength, searched strongest category first. -/

namespace Evaluator

/-- A-2-3-4-5. -/
def wheel : Nat := 0b1000000001111

/-- Highest rank, other than `skip`, held at least `n` times. -/
def oak (h : Hand) (n : Nat) (skip : Option Rank := none) : Option Rank :=
  Rank.all.toList.reverse.find? fun r => some r != skip && h.count r ≥ n

/-- The scan of `oak`, comparing against `skip` without boxing a rank. -/
private def oakGo (h : Hand) (n : Nat) (skip : Option Rank) : List Rank → Option Rank
  | [] => none
  | r :: rest => if skip.all (· != r) && h.count r ≥ n then some r else oakGo h n skip rest

private theorem oakGo_eq (h : Hand) (n : Nat) (skip : Option Rank) (l : List Rank) :
    oakGo h n skip l = l.find? fun r => some r != skip && h.count r ≥ n := by
  have same : ∀ r, skip.all (· != r) = (some r != skip) := fun r => by
    cases skip with
    | none => rfl
    | some s =>
      refine Bool.eq_iff_iff.mpr ?_
      rw [Option.all_some, bne_iff_ne, bne_iff_ne, ne_eq, ne_eq, Option.some.injEq, eq_comm]
  induction l with
  | nil => rfl
  | cons r rest ih =>
    rw [oakGo, List.find?_cons, same, ih]
    cases (some r != skip && decide (h.count r ≥ n)) <;> rfl

private def oakBits (h : Hand) (n : Nat) (skip : Option Rank) : Option Rank := oakGo h n skip Rank.all.toList.reverse

@[csimp] theorem oak_eq_oakBits : @oak = @oakBits := by
  funext h n skip
  rw [oak, oakBits, oakGo_eq]

/-- The suit holding five or more cards. -/
def flushSuit (h : Hand) : Option Suit := Suit.all.toList.find? fun suit => (h.of suit).size ≥ 5

/-- Top rank of the best five-card run in a rank mask; the wheel tops out at the five. -/
def run (ranks : Nat) : Option Rank :=
  let bits := ranks &&& (ranks <<< 1) &&& (ranks <<< 2) &&& (ranks <<< 3) &&& (ranks <<< 4)
  if bits &&& 0b1111111111111 ≠ 0 then Rank.ofMask? bits
  else if wheel &&& ranks = wheel then some .five
  else none

/-- Only the thirteen rank bits of a mask are read. -/
theorem ofMask?_congr {m m' : Nat} (same : ∀ i < 13, m.testBit i = m'.testBit i) :
    Rank.ofMask? m = Rank.ofMask? m' := by
  unfold Rank.ofMask?
  congr 1
  funext r
  exact same _ r.toFin.isLt

/-- `run` on a sixteen-bit word. -/
private def runBits (ranks : Nat) : Option Rank :=
  let r := ranks.toUInt16
  let bits := r &&& (r <<< 1) &&& (r <<< 2) &&& (r <<< 3) &&& (r <<< 4) &&& 0x1FFF
  if bits != 0 then Rank.ofMask? bits.toNat
  else if (0x100F : UInt16) &&& r == 0x100F then some .five
  else none

@[csimp] theorem run_eq_runBits : @run = @runBits := by
  funext ranks
  have low : ∀ i, ranks.toUInt16.toNat.testBit i = (decide (i < 16) && ranks.testBit i) := fun i => by
    rw [Nat.toUInt16_eq, UInt16.toNat_ofNat', Nat.testBit_mod_two_pow]
  have shifted : ∀ (k : UInt16) i, k.toNat < 16 → (ranks.toUInt16 <<< k).toNat.testBit i =
      (decide (i < 16) && decide (k.toNat ≤ i) && ranks.testBit (i - k.toNat)) := fun k i small => by
    rw [UInt16.toNat_shiftLeft, Nat.testBit_mod_two_pow, Nat.testBit_shiftLeft, low, Nat.mod_eq_of_lt small]
    by_cases hi : i < 16
    · have : i - k.toNat < 16 := by omega
      simp [hi, this]
    · simp [hi]
  have bits : (ranks &&& ranks <<< 1 &&& ranks <<< 2 &&& ranks <<< 3 &&& ranks <<< 4) &&& 0b1111111111111 =
      (ranks.toUInt16 &&& ranks.toUInt16 <<< 1 &&& ranks.toUInt16 <<< 2 &&& ranks.toUInt16 <<< 3 &&&
        ranks.toUInt16 <<< 4 &&& 0x1FFF).toNat := by
    apply Nat.eq_of_testBit_eq
    intro i
    have mask : (0b1111111111111 : Nat).testBit i = decide (i < 13) := by
      rw [show (0b1111111111111 : Nat) = 2 ^ 13 - 1 from rfl, Nat.testBit_two_pow_sub_one]
    simp only [UInt16.toNat_and, Nat.testBit_and, Nat.testBit_shiftLeft, mask, low,
      show (0x1FFF : UInt16).toNat = 0b1111111111111 from rfl,
      shifted 1 i (by decide), shifted 2 i (by decide), shifted 3 i (by decide), shifted 4 i (by decide)]
    have one : (1 : UInt16).toNat = 1 := rfl
    have two : (2 : UInt16).toNat = 2 := rfl
    have three : (3 : UInt16).toNat = 3 := rfl
    have four : (4 : UInt16).toNat = 4 := rfl
    by_cases small : i < 13
    · have : i < 16 := by omega
      simp [small, this, one, two, three, four, Bool.and_assoc]
    · simp [small]
  have wheels : (wheel &&& ranks = wheel) ↔ ((0x100F : UInt16) &&& ranks.toUInt16 == 0x100F) = true := by
    have lower : wheel &&& ranks = ((0x100F : UInt16) &&& ranks.toUInt16).toNat := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [UInt16.toNat_and, Nat.testBit_and, Nat.testBit_and, low, show (0x100F : UInt16).toNat = wheel from rfl]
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
    rw [Nat.testBit_and, show (0b1111111111111 : Nat) = 2 ^ 13 - 1 from rfl, Nat.testBit_two_pow_sub_one,
      decide_eq_true lt, Bool.and_true]
  rw [masked, bits]
  by_cases zero : word = 0
  · simp only [zero, UInt16.toNat_zero, ne_eq, not_true_eq_false, ite_false, bne_self_eq_false,
      Bool.false_eq_true, wheels]
  · have : word.toNat ≠ 0 := fun eq => zero (UInt16.toNat_inj.mp (eq.trans UInt16.toNat_zero.symm))
    simp [zero, this]

def straightFlush (h : Hand) : Option Ranking := do
  let suit ← flushSuit h
  let top ← run (h.of suit).ranks.toNat
  pure (.straightFlush top)

def fourOAK (h : Hand) : Option Ranking := (oak h 4).map .fourOAK

def fullHouse (h : Hand) : Option Ranking := do
  let trips ← oak h 3
  let pair ← oak h 2 (some trips)
  pure (.fullHouse trips pair)

def flush (h : Hand) : Option Ranking := do
  let suit ← flushSuit h
  let hi ← Rank.ofMask? (h.of suit).ranks.toNat
  pure (.flush hi)

def straight (h : Hand) : Option Ranking := (run h.ranks.toNat).map .straight

def threeOAK (h : Hand) : Option Ranking := (oak h 3).map .threeOAK

/-- Two pair, or the one pair it degrades to. -/
def pairs (h : Hand) : Option Ranking :=
  (oak h 2).map fun hi =>
    match oak h 2 (some hi) with
    | some lo => .twoPair hi lo
    | none => .onePair hi

def highCard (h : Hand) : Option Ranking := (oak h 1).map .highCard

/-- The best category in the hand. Only the empty hand has none. -/
def ranking? (h : Hand) : Option Ranking :=
  straightFlush h <|> fourOAK h <|> fullHouse h <|> flush h <|> straight h <|> threeOAK h <|> pairs h
    <|> highCard h

/-- Keeps the `n` highest bits of a rank mask. -/
def highest (mask n : Nat) : Nat :=
  ((Rank.all.toList.reverse.filter fun r => mask.testBit r.toFin.val).take n).foldl (fun m r => m ||| r.bit) 0

/-- Ranks that may serve as kickers. A flush draws its kickers from the flush suit alone, or an
off-suit card could outrank a card that is in the flush. -/
def eligible (h : Hand) (value : Ranking) : Nat :=
  let pool :=
    match value with
    | .flush _ => ((flushSuit h).map fun suit => (h.of suit).ranks.toNat).getD 0
    | _ => h.ranks.toNat
  pool &&& (0b1111111111111 ^^^ value.used)

/-- Walks the ranks high to low on a machine word, keeping the first `n` held. -/
private def highestGo (mask : UInt16) : List Rank → Nat → UInt16 → UInt16
  | [], _, acc => acc
  | r :: rest, n, acc =>
    match n with
    | 0 => acc
    | n + 1 =>
      let b : UInt16 := 1 <<< r.toFin.val.toUInt16
      if mask &&& b != 0 then highestGo mask rest n (acc ||| b) else highestGo mask rest (n + 1) acc

private theorem bit_toNat (r : Rank) : ((1 : UInt16) <<< r.toFin.val.toUInt16).toNat = r.bit := by
  revert r; decide

private theorem highestGo_eq (mask : UInt16) (l : List Rank) (n : Nat) (acc : UInt16) :
    (highestGo mask l n acc).toNat =
      ((l.filter fun r => mask.toNat.testBit r.toFin.val).take n).foldl (fun m r => m ||| r.bit) acc.toNat := by
  induction l generalizing n acc with
  | nil => cases n <;> rfl
  | cons r rest ih =>
    cases n with
    | zero => simp [highestGo]
    | succ n =>
      have held : (mask &&& 1 <<< r.toFin.val.toUInt16 != 0) = mask.toNat.testBit r.toFin.val := by
        have := Hand.and_two_pow_eq_zero mask.toNat r.toFin.val
        rw [← Nat.one_shiftLeft, ← Rank.bit, ← bit_toNat, ← UInt16.toNat_and, ← UInt16.toNat_zero,
          UInt16.toNat_inj] at this
        cases on : mask.toNat.testBit r.toFin.val <;> simp_all
      by_cases on : mask.toNat.testBit r.toFin.val
      · simp only [highestGo, held, on, ite_true, ih, List.filter_cons, List.take_succ_cons, List.foldl_cons,
          UInt16.toNat_or, bit_toNat]
      · simp only [highestGo, held, on, ih, List.filter_cons, Bool.false_eq_true, ite_false]

private def highestBits (mask n : Nat) : Nat := (highestGo mask.toUInt16 Rank.all.toList.reverse n 0).toNat

@[csimp] theorem highest_eq_highestBits : @highest = @highestBits := by
  funext mask n
  have low : ∀ r : Rank, mask.toUInt16.toNat.testBit r.toFin.val = mask.testBit r.toFin.val := fun r => by
    rw [Nat.toUInt16_eq, UInt16.toNat_ofNat', Nat.testBit_mod_two_pow,
      decide_eq_true (Nat.lt_trans r.toFin.isLt (by decide)), Bool.true_and]
  simp only [highest, highestBits, highestGo_eq, low, UInt16.toNat_zero]

/-- `Ranking.used` on a sixteen-bit word. -/
private def usedBits : Ranking → UInt16
  | .twoPair hi lo => 1 <<< hi.toFin.val.toUInt16 ||| 1 <<< lo.toFin.val.toUInt16
  | .highCard r | .onePair r | .fourOAK r | .threeOAK r | .flush r => 1 <<< r.toFin.val.toUInt16
  | _ => 0

private theorem usedBits_toNat (value : Ranking) : (usedBits value).toNat = value.used := by
  cases value <;> simp only [usedBits, Ranking.used, UInt16.toNat_or, bit_toNat] <;> rfl

/-- `eligible` on a sixteen-bit word. -/
private def eligibleBits (h : Hand) (value : Ranking) : Nat :=
  let pool : UInt16 :=
    match value with
    | .flush _ => ((flushSuit h).map fun suit => (h.of suit).ranks).getD 0
    | _ => h.ranks
  (pool &&& (0x1FFF ^^^ usedBits value)).toNat

@[csimp] theorem eligible_eq_eligibleBits : @eligible = @eligibleBits := by
  funext h value
  have pool : ∀ x : UInt16,
      (x &&& (0x1FFF ^^^ usedBits value)).toNat = x.toNat &&& (0b1111111111111 ^^^ value.used) := fun x => by
    rw [UInt16.toNat_and, UInt16.toNat_xor, usedBits_toNat]; rfl
  unfold eligible eligibleBits
  cases value <;> simp only [pool]
  cases flushSuit h <;> rfl

def kickers (h : Hand) (value : Ranking) : Kickers :=
  match value.nKickers with
  | 0 => .empty
  | n => .ofNat (highest (eligible h value) n)

end Evaluator

/-- Evaluates a hand. Only the empty hand has no strength. -/
def Strength.of? (h : Hand) : Option Strength :=
  (Evaluator.ranking? h).map fun value => .mk value (Evaluator.kickers h value)

namespace Evaluator

/-- A hand holding a card has a high card. -/
theorem isSome_highCard {h : Hand} (held : h.size ≠ 0) : (highCard h).isSome := by
  obtain ⟨c, mem⟩ := Finset.card_ne_zero.mp held
  rw [highCard, Option.isSome_map, oak, List.find?_isSome]
  refine ⟨c.rank, by cases c.rank <;> decide, ?_⟩
  simp only [decide_eq_true_eq, Bool.and_eq_true]
  refine ⟨by simp, ?_⟩
  rw [Hand.count_eq]
  exact Finset.card_pos.mpr ⟨c, Finset.mem_filter.mpr ⟨mem, rfl⟩⟩

theorem isSome_ranking? {h : Hand} (held : h.size ≠ 0) : (ranking? h).isSome := by
  have last : ∀ a b : Option Ranking, b.isSome → (a <|> b).isSome := fun a b some => by
    cases a <;> simp [HOrElse.hOrElse, OrElse.orElse, Option.orElse, some]
  unfold ranking?
  repeat apply last
  exact isSome_highCard held

end Evaluator

/-- Evaluates a hand that holds a card. -/
def Strength.of (h : Hand) (held : h.size ≠ 0) : Strength :=
  let value := (Evaluator.ranking? h).get (Evaluator.isSome_ranking? held)
  .mk value (Evaluator.kickers h value)

theorem Strength.of?_eq {h : Hand} (held : h.size ≠ 0) : Strength.of? h = some (Strength.of h held) := by
  obtain ⟨v, eq⟩ := Option.isSome_iff_exists.mp (Evaluator.isSome_ranking? held)
  simp [Strength.of?, Strength.of, eq]

/-- A hole and a board: what every showdown evaluates. -/
def Strength.ofHole (hole : Hole) (board : Hand) : Strength :=
  .of (hole.toHand.union board) fun empty => by
    have : hole.toHand.toFinset ⊆ (hole.toHand.union board).toFinset := by
      rw [Hand.toFinset_union]; exact Finset.subset_union_left
    have := Finset.card_le_card this
    rw [← Hand.size, ← Hand.size, hole.size_toHand, empty] at this
    omega

end Nlhe
