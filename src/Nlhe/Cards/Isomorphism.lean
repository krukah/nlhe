import Nlhe.Cards.Observation
import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Isomorphism

Suits are interchangeable, so an observation matters only up to relabeling its suits. The engine
picks one representative per class: it sorts the suits by a summary of what each holds and sends
the `i`-th suit in that order to `Suit i`.

That summary, the `stat` of a suit, is how many pocket and board cards it holds and their lowest
and highest ranks. It does not determine the ranks in general, but it does whenever two suits tie:
a pocket part holds at most two cards, and two suits with equal board parts of three or more
would need six board cards. That is why the representative is the same for the whole class
(`canonical_smul`), and it is the whole argument.
-/

namespace Nlhe

namespace Hand

/-- The ranks a hand holds in one suit. -/
def
  ranksOf
    (h : Hand)
    (u : Suit)
  :
    Finset Rank
  :=
    (h.of u).toFinset.image Card.rank

theorem
  mem_ranksOf
    {h : Hand}
    {u : Suit}
    {r : Rank}
  :
    r ∈ h.ranksOf u ↔ Card.of r u ∈ h.toFinset
  :=
    by
    simp only [ranksOf, toFinset_of, Finset.mem_image, Finset.mem_filter]
    constructor
    · rintro ⟨c, ⟨held, rfl⟩, rfl⟩
      rwa [Card.of_rank_suit]
    · intro held
      exact ⟨_, ⟨held, Card.suit_of _ _⟩, Card.rank_of _ _⟩

theorem
  size_of
    (h : Hand)
    (u : Suit)
  :
    (h.of u).size = (h.ranksOf u).card
  :=
    by
    rw [size, ranksOf, Finset.card_image_of_injOn]
    intro a held b held' same
    simp only [Finset.coe_filter, toFinset_of, Set.mem_ofPred_eq] at held held'
    exact (Card.eq_iff a b).mpr ⟨same, held.2.trans held'.2.symm⟩

theorem
  minRank_of
    (h : Hand)
    (u : Suit)
  :
    (h.of u).minRank = (h.ranksOf u).min
  :=
    minRank_eq _

theorem
  maxRank_of
    (h : Hand)
    (u : Suit)
  :
    (h.of u).maxRank = (h.ranksOf u).max
  :=
    maxRank_eq _

theorem
  card_ranksOf_le
    (h : Hand)
    (u : Suit)
  :
    (h.ranksOf u).card ≤ h.size
  :=
    by
    rw [← size_of, size, size, toFinset_of]
    exact Finset.card_filter_le _ _

theorem
  card_ranksOf_add_le
    (h     : Hand)
    {u     : Suit}
    {v     : Suit}
    (apart : u ≠ v)
  :
    (h.ranksOf u).card + (h.ranksOf v).card ≤ h.size
  :=
    by
    rw [
      ← size_of,
      ← size_of,
      size,
      size,
      size,
      toFinset_of,
      toFinset_of,
      ← Finset.card_union_of_disjoint
    ]
    · exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    · exact Finset.disjoint_filter.mpr fun _ _ is is' => apart (is.symm.trans is')

theorem
  eq_of_ranksOf
    {a    : Hand}
    {b    : Hand}
    (same : ∀ u, a.ranksOf u = b.ranksOf u)
  :
    a = b
  :=
    by
    refine toFinset_injective (Finset.ext fun c => ?_)
    rw [← Card.of_rank_suit c, ← mem_ranksOf, ← mem_ranksOf, same]

end Hand

namespace Permutation

theorem
  ranksOf_image
    (p : Permutation)
    (h : Hand)
    (u : Suit)
  :
    (p.image h).ranksOf (p.map u) = h.ranksOf u
  :=
    by
    ext r
    have moved : Card.of r (p.map u) = p.act (Card.of r u) := by simp [act]
    rw [
      Hand.mem_ranksOf,
      Hand.mem_ranksOf,
      toFinset_image,
      moved,
      p.act_injective.mem_finset_image
    ]

end Permutation

/-- At most two ranks are fixed by how many there are, the lowest and the highest. -/
theorem
  Finset.eq_of_card_le_two
    {a    : Finset Rank}
    {b    : Finset Rank}
    (card : a.card = b.card)
    (two  : a.card ≤ 2)
    (low  : a.min = b.min)
    (high : a.max = b.max)
  :
    a = b
  :=
    by
    rcases a.eq_empty_or_nonempty with rfl | full
    · exact (Finset.card_eq_zero.mp card.symm).symm
    have full' : b.Nonempty := Finset.card_pos.mp (card ▸ full.card_pos)
    have ends :
        ∀ s : Finset Rank, (full : s.Nonempty) → s.card ≤ 2 → s = {s.min' full, s.max' full} := by
      intro s full two
      refine (Finset.eq_of_subset_of_card_le (by simp [Finset.insert_subset_iff, Finset.min'_mem, Finset.max'_mem])
        ?_).symm
      rcases Nat.lt_or_ge 1 s.card with more | one
      · rw [Finset.card_pair (Finset.min'_lt_max'_of_card s more).ne]
        exact two
      · exact one.trans (Finset.card_pos.mpr (Finset.insert_nonempty _ _))
    have low' : a.min' full = b.min' full' := WithTop.coe_injective (by rw [Finset.coe_min', Finset.coe_min', low])
    have high' : a.max' full = b.max' full' := WithBot.coe_injective (by rw [Finset.coe_max', Finset.coe_max', high])
    rw [ends a full two, ends b full' (card ▸ two), low', high']

namespace Observation

/-- A rank or none, as a digit that sorts none first: the engine orders `Option<Rank>` so. -/
def
  digit
  :
    Option Rank → Nat
  | none => 0
  | some r => r.toFin.val + 1

theorem
  digit_lt
    (x : Option Rank)
  :
    digit x < 14
  :=
    by
    cases x with
    | none => decide
    | some r => exact Nat.succ_lt_succ r.toFin.isLt

theorem
  digit_injective
  :
    Function.Injective digit
  :=
    by
    intro x y same
    cases x <;> cases y <;> simp_all [digit, Rank.toFin_injective.eq_iff, Fin.val_inj]

/-- What a suit holds, as one number in the engine's sort order: pocket and board sizes, then their
lowest ranks, then their highest. -/
def
  stat
    (o : Observation)
    (u : Suit)
  :
    Nat
  :=
    let p := o.pocket.toHand.of u
    let b := o.board.of u
    ((((p.size * 16 + b.size) * 16 + digit p.minRank) * 16 + digit b.minRank) * 16 + digit p.maxRank) * 16 +
      digit b.maxRank

theorem
  stat_smul
    (p : Permutation)
    (o : Observation)
    (u : Suit)
  :
    stat (p • o) (p.map u) = stat o u
  :=
    by
    simp only [
      stat,
      Hand.size_of,
      Hand.minRank_of,
      Hand.maxRank_of,
      pocket_smul,
      Hole.toHand_smul,
      board_smul,
      Permutation.ranksOf_image
    ]

private theorem
  card_ranksOf_lt
    (h : Hand)
    (u : Suit)
  :
    (h.ranksOf u).card < 16
  :=
    lt_of_le_of_lt (Finset.card_le_univ _) (by
      rw [Rank.card]
      decide)

/-- Suits with equal stats hold the same ranks, in the pocket and on the board. -/
theorem
  ranksOf_eq_of_stat
    {o    : Observation}
    {v    : Suit}
    {w    : Suit}
    (same : stat o v = stat o w)
  :
    o.pocket.toHand.ranksOf v = o.pocket.toHand.ranksOf w ∧ o.board.ranksOf v = o.board.ranksOf w
  :=
    by
    rcases eq_or_ne v w with rfl | apart
    · exact ⟨rfl, rfl⟩
    simp only [stat, Hand.size_of, Hand.minRank_of, Hand.maxRank_of] at same
    have := card_ranksOf_lt o.pocket.toHand v
    have := card_ranksOf_lt o.pocket.toHand w
    have := card_ranksOf_lt o.board v
    have := card_ranksOf_lt o.board w
    have := digit_lt (o.pocket.toHand.ranksOf v).min
    have := digit_lt (o.pocket.toHand.ranksOf w).min
    have := digit_lt (o.board.ranksOf v).min
    have := digit_lt (o.board.ranksOf w).min
    have := digit_lt (o.pocket.toHand.ranksOf v).max
    have := digit_lt (o.pocket.toHand.ranksOf w).max
    have := digit_lt (o.board.ranksOf v).max
    have := digit_lt (o.board.ranksOf w).max
    have pocketCard : (o.pocket.toHand.ranksOf v).card = (o.pocket.toHand.ranksOf w).card := by omega
    have boardCard : (o.board.ranksOf v).card = (o.board.ranksOf w).card := by omega
    have pocketLow := digit_injective
      (show digit (o.pocket.toHand.ranksOf v).min = digit (o.pocket.toHand.ranksOf w).min by omega)
    have boardLow := digit_injective (show digit (o.board.ranksOf v).min = digit (o.board.ranksOf w).min by omega)
    have pocketHigh := digit_injective
      (show digit (o.pocket.toHand.ranksOf v).max = digit (o.pocket.toHand.ranksOf w).max by omega)
    have boardHigh := digit_injective (show digit (o.board.ranksOf v).max = digit (o.board.ranksOf w).max by omega)
    refine ⟨Finset.eq_of_card_le_two pocketCard ?_ pocketLow pocketHigh,
      Finset.eq_of_card_le_two boardCard ?_ boardLow boardHigh⟩
    · exact o.pocket.size_toHand ▸ Hand.card_ranksOf_le _ _
    · have := Hand.card_ranksOf_add_le o.board apart
      have := o.size_board
      have := o.street.nBoard_le
      omega

/-- The stat with the suit as tiebreaker: the engine's sort key, now with no ties. -/
def
  key
    (o : Observation)
    (u : Suit)
  :
    Nat
  :=
    stat o u * 4 + u.toFin.val

theorem
  key_injective
    (o : Observation)
  :
    Function.Injective (key o)
  :=
    fun t u same => by
      have := t.toFin.isLt
      have := u.toFin.isLt
      unfold key at same
      exact Suit.toFin_injective (Fin.ext (by omega))

/-- Where a suit lands in the sorted order: how many suits sort before it. -/
def
  position
    (o : Observation)
    (u : Suit)
  :
    Fin 4
  :=
    ⟨(Finset.univ.filter fun t => key o t < key o u).card, by
      have : (Finset.univ.filter fun t => key o t < key o u) ⊆ Finset.univ.erase u := fun t held => by
        simp only [Finset.mem_filter] at held
        exact Finset.mem_erase.mpr ⟨fun eq => (lt_irrefl _ (eq ▸ held.2)), Finset.mem_univ _⟩
      refine lt_of_le_of_lt (Finset.card_le_card this) ?_
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Suit.card]
      decide⟩

theorem
  val_position
    (o : Observation)
    (u : Suit)
  :
    (position o u : Nat) = (Finset.univ.filter fun t => key o t < key o u).card
  :=
    rfl

theorem
  position_lt_position
    {o   : Observation}
    {t   : Suit}
    {u   : Suit}
    (lt  : key o t < key o u)
  :
    position o t < position o u
  :=
    by
    rw [Fin.lt_def, val_position, val_position]
    refine (Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨t, ?_, ?_⟩))
    · intro x held
      simp only [Finset.mem_filter] at held ⊢
      exact ⟨held.1, held.2.trans lt⟩
    · simpa using lt
    · simp

theorem
  position_injective
    (o : Observation)
  :
    Function.Injective (position o)
  :=
    fun t u same => by
      rcases lt_trichotomy (key o t) (key o u) with lt | eq | gt
      · exact absurd same (position_lt_position lt).ne
      · exact key_injective o eq
      · exact absurd same (position_lt_position gt).ne'

private theorem
  sorting_injective
    (o : Observation)
  :
    Function.Injective fun u => Suit.ofFin (position o u)
  :=
    fun t u same => position_injective o (by simpa using congrArg Suit.toFin same)

/-- The relabeling that sorts the suits: the engine's `Permutation::from(&observation)`. -/
def
  relabeling
    (o : Observation)
  :
    Permutation
  :=
    (Permutation.ofImages? (Vector.ofFn fun i => Suit.ofFin (position o (Suit.ofFin i)))).get (by
      obtain ⟨p, found, -⟩ := Permutation.ofImages?_ofFn _ (sorting_injective o)
      rw [found]
      rfl)

theorem
  map_relabeling
    (o : Observation)
    (u : Suit)
  :
    (relabeling o).map u = Suit.ofFin (position o u)
  :=
    by
    obtain ⟨p, found, maps⟩ := Permutation.ofImages?_ofFn _ (sorting_injective o)
    simp only [relabeling, found, Option.get_some, maps]

/-! ### The sorted stats are a class invariant -/

/-- How many suits have a stat below `a`. -/
def
  below
    (o : Observation)
    (a : Nat)
  :
    Nat
  :=
    (Finset.univ.filter fun t => stat o t < a).card

/-- How many suits have a stat of at most `a`. -/
def
  atMost
    (o : Observation)
    (a : Nat)
  :
    Nat
  :=
    (Finset.univ.filter fun t => stat o t ≤ a).card

theorem
  below_le_position
    (o : Observation)
    (u : Suit)
  :
    below o (stat o u) ≤ position o u
  :=
    by
    rw [val_position]
    refine Finset.card_le_card fun t held => ?_
    have lt := (Finset.mem_filter.mp held).2
    have := t.toFin.isLt
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
      unfold key
      omega⟩

theorem
  position_lt_atMost
    (o : Observation)
    (u : Suit)
  :
    (position o u : Nat) < atMost o (stat o u)
  :=
    by
    have sub :
        (Finset.univ.filter fun t => key o t < key o u)
          ⊆ (Finset.univ.filter fun t => stat o t ≤ stat o u).erase u := by
      intro t held
      have lt := (Finset.mem_filter.mp held).2
      unfold key at lt
      have := u.toFin.isLt
      have := t.toFin.isLt
      refine Finset.mem_erase.mpr
        ⟨fun eq => by
          subst eq
          omega, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩⟩
    have := Finset.card_le_card sub
    rw [Finset.card_erase_of_mem (by simp)] at this
    have : 0 < atMost o (stat o u) := Finset.card_pos.mpr ⟨u, by simp⟩
    rw [val_position]
    unfold atMost at *
    omega

theorem
  below_smul
    (p : Permutation)
    (o : Observation)
    (a : Nat)
  :
    below (p • o) a = below o a
  :=
    (Finset.card_equiv p.toPerm fun t => by simp [Permutation.toPerm, stat_smul]).symm

theorem
  atMost_smul
    (p : Permutation)
    (o : Observation)
    (a : Nat)
  :
    atMost (p • o) a = atMost o a
  :=
    (Finset.card_equiv p.toPerm fun t => by simp [Permutation.toPerm, stat_smul]).symm

/-- One stat sits at each place in the sorted order. -/
theorem
  eq_of_place
    {o     : Observation}
    {i     : Nat}
    {a     : Nat}
    {b     : Nat}
    (a₁    : below o a ≤ i)
    (a₂    : i < atMost o a)
    (b₁    : below o b ≤ i)
    (b₂    : i < atMost o b)
  :
    a = b
  :=
    by
    have order : ∀ {a b}, a < b → atMost o a ≤ below o b := fun lt =>
      Finset.card_le_card fun t held => by
        simp only [Finset.mem_filter] at held ⊢
        exact ⟨held.1, lt_of_le_of_lt held.2 lt⟩
    rcases lt_trichotomy a b with lt | eq | gt
    · exact absurd (order lt) (by omega)
    · exact eq
    · exact absurd (order gt) (by omega)

/-! ### The canonical form -/

/-- The class representative: the engine's `Isomorphism::from(observation)`, unwrapped. -/
def
  canonical
    (o : Observation)
  :
    Observation
  :=
    relabeling o • o

/-- Relabeling suits first does not change the representative. -/
theorem
  canonical_smul
    (p : Permutation)
    (o : Observation)
  :
    canonical (p • o) = canonical o
  :=
    by
    have onto : ∀ q : Permutation, Function.Surjective q.map := fun q =>
      Finite.injective_iff_surjective.mp fun _ _ => q.map_injective
    have meet :
        ∀ slot, ∃ v w, (relabeling o).map v = slot ∧ (relabeling (p • o)).map (p.map w) = slot ∧
          o.pocket.toHand.ranksOf v = o.pocket.toHand.ranksOf w ∧ o.board.ranksOf v = o.board.ranksOf w := by
      intro slot
      obtain ⟨v, hv⟩ := onto (relabeling o) slot
      obtain ⟨w', hw'⟩ := onto (relabeling (p • o)) slot
      obtain ⟨w, rfl⟩ := onto p w'
      refine ⟨v, w, hv, hw', ranksOf_eq_of_stat ?_⟩
      have place : position o v = position (p • o) (p.map w) := by
        rw [map_relabeling] at hv hw'
        simpa using congrArg Suit.toFin (hv.trans hw'.symm)
      have w₁ := below_le_position (p • o) (p.map w)
      have w₂ := position_lt_atMost (p • o) (p.map w)
      rw [stat_smul, below_smul] at w₁
      rw [stat_smul, atMost_smul] at w₂
      exact eq_of_place (below_le_position o v) (position_lt_atMost o v) (place ▸ w₁) (place ▸ w₂)
    have part :
        ∀ (q : Permutation) (h : Hand) (u : Suit), (q.image h).ranksOf (q.map u) = h.ranksOf u :=
      Permutation.ranksOf_image
    refine ext (Hole.ext (Hand.eq_of_ranksOf fun slot => ?_)) (Hand.eq_of_ranksOf fun slot => ?_) <;>
      obtain ⟨v, w, hv, hw, pocket, board⟩ := meet slot
    · calc _ = (p • o).pocket.toHand.ranksOf (p.map w) := by
            rw [
              canonical,
              pocket_smul,
              Hole.toHand_smul,
              ← hw,
              part
            ]
        _ = o.pocket.toHand.ranksOf v := by rw [pocket_smul, Hole.toHand_smul, part, pocket]
        _ = _ := by rw [
          canonical,
          pocket_smul,
          Hole.toHand_smul,
          ← hv,
          part
        ]
    · calc _ = (p • o).board.ranksOf (p.map w) := by rw [canonical, board_smul, ← hw, part]
        _ = o.board.ranksOf v := by rw [board_smul, part, board]
        _ = _ := by rw [canonical, board_smul, ← hv, part]

theorem
  canonical_canonical
    (o : Observation)
  :
    canonical (canonical o) = canonical o
  :=
    canonical_smul _ _

/-- Two observations share a representative exactly when a relabeling takes one to the other. -/
theorem
  canonical_eq_iff
    {a : Observation}
    {b : Observation}
  :
    canonical a = canonical b ↔ ∃ p : Permutation, p • a = b
  :=
    by
    constructor
    · intro same
      refine ⟨(relabeling b)⁻¹ * relabeling a, ?_⟩
      rw [
        mul_smul,
        ← canonical,
        same,
        canonical,
        inv_smul_smul
      ]
    · rintro ⟨p, rfl⟩
      exact (canonical_smul p a).symm

/-- Already the representative: the engine's `Isomorphism::is_canonical`. -/
def
  isCanonical
    (o : Observation)
  :
    Bool
  :=
    relabeling o == 1

theorem
  position_lt_iff
    {o   : Observation}
    {t   : Suit}
    {u   : Suit}
  :
    position o t < position o u ↔ key o t < key o u
  :=
    by
    refine ⟨fun lt => ?_, position_lt_position⟩
    rcases lt_trichotomy (key o t) (key o u) with less | eq | more
    · exact less
    · exact absurd lt (by
        rw [key_injective o eq]
        exact lt_irrefl _)
    · exact absurd lt (position_lt_position more).asymm

private theorem
  card_below_slot
  :
    ∀ a : Suit, (Finset.univ.filter fun t : Suit => t.toFin < a.toFin).card = a.toFin
  :=
    by
    decide

/-- A representative sorts its own suits in place. -/
theorem
  relabeling_canonical
    (o : Observation)
  :
    relabeling (canonical o) = 1
  :=
    by
    have onto : Function.Surjective (relabeling o).map :=
      Finite.injective_iff_surjective.mp fun _ _ => (relabeling o).map_injective
    have slot : ∀ v, ((relabeling o).map v).toFin = position o v := fun v => by rw [map_relabeling, Suit.toFin_ofFin]
    have sorted :
        ∀ a b : Suit, a.toFin < b.toFin → key (canonical o) a < key (canonical o) b := by
      intro a b lt
      obtain ⟨v, rfl⟩ := onto a
      obtain ⟨w, rfl⟩ := onto b
      rw [slot, slot] at lt
      have := position_lt_iff.mp lt
      unfold key at this ⊢
      rw [
        canonical,
        stat_smul,
        stat_smul,
        slot,
        slot
      ]
      have := (position o v).isLt
      have := (position o w).isLt
      have : (position o v : Nat) < position o w := lt
      omega
    refine Permutation.ext fun a => ?_
    rw [map_relabeling, Permutation.map_one]
    refine Suit.toFin_injective (Fin.ext ?_)
    rw [Suit.toFin_ofFin, val_position, ← card_below_slot a]
    congr 1
    ext t
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro lt
      rcases lt_trichotomy t.toFin a.toFin with less | eq | more
      · exact less
      · exact absurd lt (by
          rw [Suit.toFin_injective eq]
          exact lt_irrefl _)
      · exact absurd lt (sorted a t more).asymm
    · exact sorted t a

theorem
  isCanonical_iff
    {o : Observation}
  :
    isCanonical o = true ↔ canonical o = o
  :=
    by
    rw [isCanonical, beq_iff_eq]
    constructor
    · intro is
      rw [canonical, is, one_smul]
    · intro fixed
      rw [← fixed, relabeling_canonical]

end Observation

/-- A suit-relabeling class of observations, held as its canonical member: the engine's
`Isomorphism`. -/
structure
  Isomorphism
  where
    private mk ::
    private observation : Observation
    private fixed       : observation.canonical = observation

namespace Isomorphism

/-- The class of an observation: the engine's `Isomorphism::from(observation)`. -/
def
  «of»
    (o : Observation)
  :
    Isomorphism
  :=
    ⟨o.canonical, o.canonical_canonical⟩

/-- The canonical member: the engine's `Observation::from(isomorphism)`. -/
def
  toObservation
    (i : Isomorphism)
  :
    Observation
  :=
    i.observation

@[simp]
theorem
  toObservation_of
    (o : Observation)
  :
    (Isomorphism.of o).toObservation = o.canonical
  :=
    rfl

theorem
  canonical_toObservation
    (i : Isomorphism)
  :
    i.toObservation.canonical = i.toObservation
  :=
    i.fixed

@[ext]
theorem
  ext
    {a    : Isomorphism}
    {b    : Isomorphism}
    (same : a.toObservation = b.toObservation)
  :
    a = b
  :=
    by
    cases a
    cases b
    cases same
    rfl

instance
  :
    DecidableEq Isomorphism
  :=
    fun a b =>
      if same : a.toObservation = b.toObservation then isTrue (ext same)
      else isFalse fun eq => same (eq ▸ rfl)

@[simp]
theorem
  of_toObservation
    (i : Isomorphism)
  :
    Isomorphism.of i.toObservation = i
  :=
    ext i.canonical_toObservation

theorem
  of_eq_of_iff
    {a : Observation}
    {b : Observation}
  :
    Isomorphism.of a = Isomorphism.of b ↔ ∃ p : Permutation, p • a = b
  :=
    ⟨fun same => Observation.canonical_eq_iff.mp (congrArg toObservation same),
      fun rel => ext (Observation.canonical_eq_iff.mpr rel)⟩

/-- The classes are the orbits of the relabelings. -/
def
  equivOrbits
  :
    Isomorphism ≃ MulAction.orbitRel.Quotient Permutation Observation
  where
    toFun i := Quotient.mk _ i.toObservation
    invFun   := Quotient.lift Isomorphism.of fun a b rel => by
      obtain ⟨p, moved⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp rel)
      exact (of_eq_of_iff.mpr ⟨p, moved⟩).symm
    left_inv := of_toObservation
    right_inv q := Quotient.inductionOn q fun o =>
      Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨Observation.relabeling o, rfl⟩))

/-- Canonical observations are the classes. -/
def
  equivCanonical
  :
    Isomorphism ≃ {o : Observation // o.isCanonical = true}
  where
    toFun i := ⟨i.toObservation, Observation.isCanonical_iff.mpr i.canonical_toObservation⟩
    invFun o := ⟨o.1, Observation.isCanonical_iff.mp o.2⟩
    left_inv _ := rfl
    right_inv _ := rfl

/-- For proofs only. -/
noncomputable instance
  :
    Fintype Isomorphism
  :=
    Fintype.ofEquiv _ equivCanonical.symm

/-- The street of the class. -/
def
  street
    (i : Isomorphism)
  :
    Street
  :=
    i.toObservation.street

instance
  :
    ToString Isomorphism
  :=
    ⟨fun i => toString i.toObservation⟩

instance
  :
    Repr Isomorphism
  :=
    ⟨fun i _ => toString i⟩

end Isomorphism

end Nlhe
