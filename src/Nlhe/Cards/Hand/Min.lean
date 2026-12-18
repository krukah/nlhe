import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Finset
import Nlhe.Cards.Hand.Ops
import Nlhe.Cards.Hand.Ops.Overlaps
import Nlhe.Cards.Hand.Size
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Scan
import Nlhe.Cards.Hand.Scan.Spec

namespace Nlhe

namespace Hand

/-- The lowest card. -/
def
  min
    (h : Hand)
  :
    Option Card
  :=
    h.toFinset.min

/-- The highest card. -/
def
  max
    (h : Hand)
  :
    Option Card
  :=
    h.toFinset.max

private def
  minBits
    (h : Hand)
  :
    Option Card
  :=
    if nonzero : h.bits = 0 then none else some (Card.ofIndex ⟨scan 7 h.bits, scan_lt nonzero⟩)

private def
  maxBits
    (h : Hand)
  :
    Option Card
  :=
    if nonzero : h.bits = 0 then none else some (Card.ofIndex ⟨h.bits.log2.toNat, log2_lt nonzero⟩)

private theorem
  toFinset_eq_empty
    {h    : Hand}
    (zero : h.bits = 0)
  :
    h.toFinset = ∅
  :=
    by
    rw [bits_eq_zero.mp zero, toFinset_empty]

private theorem
  mem_toFinset_ofIndex
    {h : Hand}
    {i : Fin 52}
  :
    Card.ofIndex i ∈ h.toFinset ↔ h.bits.toNat.testBit i = true
  :=
    by
    rw [mem_toFinset, contains_eq, Card.index_ofIndex]

private theorem
  toFinset_min_eq
    {h       : Hand}
    (nonzero : ¬h.bits = 0)
  :
    h.toFinset.min = some (Card.ofIndex ⟨scan 7 h.bits, scan_lt nonzero⟩)
  :=
    by
    have ⟨set, below⟩ := scan_spec 7 h.bits (Nat.lt_trans h.small (by decide)) (bits_ne_zero nonzero)
    refine min_eq_coe (mem_toFinset_ofIndex.mpr set) fun d mem => ?_
    rw [Card.le_iff, Card.index_ofIndex, Fin.le_def]
    change scan 7 h.bits ≤ d.index.val
    by_contra lt
    rw [mem_toFinset, contains_eq, below _ (by omega)] at mem
    exact Bool.false_ne_true mem

private theorem
  toFinset_max_eq
    {h       : Hand}
    (nonzero : ¬h.bits = 0)
  :
    h.toFinset.max = some (Card.ofIndex ⟨h.bits.log2.toNat, log2_lt nonzero⟩)
  :=
    by
    have set : h.bits.toNat.testBit h.bits.toNat.log2 = true := Nat.testBit_log2 (bits_ne_zero nonzero)
    refine max_eq_coe (mem_toFinset_ofIndex.mpr set) fun d mem => ?_
    rw [Card.le_iff, Card.index_ofIndex, Fin.le_def]
    by_contra lt
    have above : h.bits.toNat < 2 ^ d.index.val := (Nat.log2_lt (bits_ne_zero nonzero)).mp (Nat.lt_of_not_le lt)
    rw [mem_toFinset, contains_eq, Nat.testBit_lt_two_pow above] at mem
    exact Bool.false_ne_true mem

@[csimp]
theorem
  min_eq_minBits
  :
    @min = @minBits
  :=
    by
    funext h
    unfold min minBits
    split
    · next zero =>
        rw [toFinset_eq_empty zero]
        rfl
    · next nonzero => exact toFinset_min_eq nonzero

@[csimp]
theorem
  max_eq_maxBits
  :
    @max = @maxBits
  :=
    by
    funext h
    unfold max maxBits
    split
    · next zero =>
        rw [toFinset_eq_empty zero]
        rfl
    · next nonzero => exact toFinset_max_eq nonzero

theorem
  min_mem
    {h  : Hand}
    {c  : Card}
    (eq : h.min = some c)
  :
    h.contains c = true
  :=
    mem_toFinset.mp (Finset.mem_of_min eq)

theorem
  min_le
    {h    : Hand}
    {c    : Card}
    {d    : Card}
    (eq   : h.min = some c)
    (held : h.contains d = true)
  :
    c ≤ d
  :=
    Finset.min_le_of_eq (mem_toFinset.mpr held) eq

theorem
  min_eq_none
    {h : Hand}
  :
    h.min = none ↔ h = empty
  :=
    by
    rw [← toFinset_injective.eq_iff, toFinset_empty]
    exact Finset.min_eq_top

/-- The lowest rank held: the engine's `hand.min_rank()`. -/
def
  minRank
    (h : Hand)
  :
    Option Rank
  :=
    h.min.map Card.rank

/-- The highest rank held: the engine's `hand.max_rank()`. -/
def
  maxRank
    (h : Hand)
  :
    Option Rank
  :=
    h.max.map Card.rank

theorem
  minRank_eq
    (h : Hand)
  :
    h.minRank = (h.toFinset.image Card.rank).min
  :=
    by
    unfold minRank
    cases eq : h.min with
    | none =>
      rw [min_eq_none.mp eq, toFinset_empty, Finset.image_empty]
      rfl
    | some c =>
      exact (min_eq_coe (Finset.mem_image_of_mem _ (mem_toFinset.mpr (min_mem eq))) fun r mem => by
        obtain ⟨d, held, rfl⟩ := Finset.mem_image.mp mem
        exact Card.rank_mono (min_le eq (mem_toFinset.mp held))).symm

theorem
  maxRank_eq
    (h : Hand)
  :
    h.maxRank = (h.toFinset.image Card.rank).max
  :=
    by
    unfold maxRank max
    cases eq : h.toFinset.max with
    | bot =>
      rw [Finset.max_eq_bot.mp eq, Finset.image_empty]
      rfl
    | coe c =>
      exact (max_eq_coe (Finset.mem_image_of_mem _ (Finset.mem_of_max eq)) fun r mem => by
        obtain ⟨d, held, rfl⟩ := Finset.mem_image.mp mem
        exact Card.rank_mono (Finset.le_max_of_eq held eq)).symm

end Hand
end Nlhe
