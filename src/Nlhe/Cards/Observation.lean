import Nlhe.Cards.Permutation
import Nlhe.Cards.Permutation.Image
import Nlhe.Cards.HandIterator
import Nlhe.Cards.HandIterator.Of
import Nlhe.Cards.Street
import Nlhe.Cards.Hole

namespace Nlhe

/-- What one player sees: a hole and a board the size of some street's, none shared. Laid out as
in the engine, two `Hand` words, the first a `Hole`; the invariants the engine asserts in debug
builds are carried here as proofs. -/
structure
  Observation
  where
    private mk ::
    private pocket' : Hole
    private board'  : Hand
    private sizes   : (Street.ofBoard? board'.size).isSome
    private apart   : pocket'.toHand.overlaps board' = false

namespace Observation

/-- The engine's `observation.pocket()`. -/
def
  pocket
    (o : Observation)
  :
    Hole
  :=
    o.pocket'

/-- The public cards: the engine's `observation.public()` (`public` is a Lean keyword). -/
def
  board
    (o : Observation)
  :
    Hand
  :=
    o.board'

/-- The street the board is on: the engine's `observation.street()`. -/
def
  street
    (o : Observation)
  :
    Street
  :=
    (Street.ofBoard? o.board.size).get o.sizes

theorem
  size_board
    (o : Observation)
  :
    o.board.size = o.street.nBoard
  :=
    (Street.nBoard_of_ofBoard? (Option.some_get o.sizes).symm).symm

theorem
  disjoint
    (o : Observation)
  :
    Disjoint o.pocket.toHand.toFinset o.board.toFinset
  :=
    by
    have := o.apart
    rw [← Bool.not_eq_true, Hand.overlaps_iff, not_not] at this
    exact this

@[ext]
theorem
  ext
    {a      : Observation}
    {b      : Observation}
    (pocket : a.pocket = b.pocket)
    (board  : a.board = b.board)
  :
    a = b
  :=
    by
    cases a
    cases b
    simp_all [Observation.pocket, Observation.board]

instance
  :
    DecidableEq Observation
  :=
    fun a b =>
      if same : a.pocket = b.pocket ∧ a.board = b.board then isTrue (ext same.1 same.2)
      else isFalse fun eq => same (eq ▸ ⟨rfl, rfl⟩)

/-- A hole and a board of a street's size, apart. -/
def
  ofHole?
    (pocket : Hole)
    (board  : Hand)
  :
    Option Observation
  :=
    if valid : (Street.ofBoard? board.size).isSome ∧ pocket.toHand.overlaps board = false then
      some ⟨pocket, board, valid.1, valid.2⟩
    else none

theorem
  sized
    (o : Observation)
  :
    (Street.ofBoard? o.board.size).isSome
  :=
    o.sizes

theorem
  overlaps_pocket_board
    (o : Observation)
  :
    o.pocket.toHand.overlaps o.board = false
  :=
    o.apart

@[simp]
theorem
  ofHole?_pocket_board
    (o : Observation)
  :
    ofHole? o.pocket o.board = some o
  :=
    by
    simp [
      ofHole?,
      o.sizes,
      o.apart,
      Observation.pocket,
      Observation.board
    ]

theorem
  ofHole?_some
    {pocket : Hole}
    {board  : Hand}
    {o      : Observation}
    (eq     : ofHole? pocket board = some o)
  :
    o.pocket = pocket ∧ o.board = board
  :=
    by
    unfold ofHole? at eq
    split at eq
    · cases eq
      exact ⟨rfl, rfl⟩
    · cases eq

/-- The engine's `Observation::from((pocket, board))`, checking what it asserts. -/
def
  ofHands?
    (pocket : Hand)
    (board  : Hand)
  :
    Option Observation
  :=
    (Hole.ofHand? pocket).bind (ofHole? · board)

/-- Observations are a hole and a board of a street's size, apart. -/
def
  equivParts
  :
    Observation ≃
      {x : Hole × Hand // (Street.ofBoard? x.2.size).isSome ∧ x.1.toHand.overlaps x.2 = false}
  where
    toFun o := ⟨(o.pocket, o.board), o.sizes, o.apart⟩
    invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2⟩
    left_inv _ := rfl
    right_inv _ := rfl

/-- For proofs only. -/
noncomputable instance
  :
    Fintype Observation
  :=
    Fintype.ofEquiv _ equivParts.symm

/-- Every card seen: the engine's `Hand::from(observation)`. -/
def
  toHand
    (o : Observation)
  :
    Hand
  :=
    o.pocket.toHand.union o.board

/-! ### Relabeling suits -/

theorem
  image_overlaps
    (p   : Permutation)
    (a   : Hand)
    (b   : Hand)
  :
    (p.image a).overlaps (p.image b) = a.overlaps b
  :=
    by
    apply Bool.eq_iff_iff.mpr
    rw [
      Hand.overlaps_iff,
      Hand.overlaps_iff,
      Permutation.toFinset_image,
      Permutation.toFinset_image,
      Finset.disjoint_image p.act_injective
    ]

/-- Relabels the suits of pocket and board alike: the engine's `permutation.permute(observation)`. -/
def
  permute
    (p : Permutation)
    (o : Observation)
  :
    Observation
  :=
    ⟨p • o.pocket, p.image o.board, by
      rw [Permutation.size_image]
      exact o.sizes,
      by
        rw [Hole.toHand_smul, image_overlaps]
        exact o.apart⟩

@[simp]
theorem
  pocket_permute
    (p : Permutation)
    (o : Observation)
  :
    (permute p o).pocket = p • o.pocket
  :=
    rfl

@[simp]
theorem
  board_permute
    (p : Permutation)
    (o : Observation)
  :
    (permute p o).board = p.image o.board
  :=
    rfl

/-- The relabelings act on observations. -/
instance
  :
    MulAction Permutation Observation
  where
    smul := permute
    one_smul _ := ext (one_smul _ _) (Permutation.image_one _)
    mul_smul _ _ _ := ext (mul_smul _ _ _) (Permutation.image_mul _ _ _)

theorem
  smul_def
    (p : Permutation)
    (o : Observation)
  :
    p • o = permute p o
  :=
    rfl

@[simp]
theorem
  pocket_smul
    (p : Permutation)
    (o : Observation)
  :
    (p • o).pocket = p • o.pocket
  :=
    rfl

@[simp]
theorem
  board_smul
    (p : Permutation)
    (o : Observation)
  :
    (p • o).board = p.image o.board
  :=
    rfl

/-! ### Futures -/

/-- Every next-street observation: the engine's `observation.children()`. -/
def
  children
    (o : Observation)
  :
    List Observation
  :=
    match o.street.next? with
    | none => []
    | some s => (HandIterator.of s.nRevealed o.toHand).toList.filterMap fun reveal =>
        ofHole? o.pocket (o.board.union reveal)

/-- Every hole an opponent could hold: two cards the observer cannot see. -/
noncomputable def
  villains
    (o : Observation)
  :
    Finset Hole
  :=
    Finset.univ.filter fun v => Disjoint v.toHand.toFinset o.toHand.toFinset

/-- The same holes as the engine walks them: `HandIterator::from((2, observed))`. -/
def
  villainList
    (o : Observation)
  :
    List Hole
  :=
    (HandIterator.of 2 o.toHand).toList.filterMap Hole.ofHand?

theorem
  mem_villainList
    {o : Observation}
    {v : Hole}
  :
    v ∈ o.villainList ↔ Disjoint v.toHand.toFinset o.toHand.toFinset
  :=
    by
    simp only [
      villainList,
      List.mem_filterMap,
      Hole.ofHand?_eq_some,
      HandIterator.mem_toList_of two_pos
        (by decide : 2 ≤ 52)
    ]
    exact ⟨fun ⟨_, ⟨_, clear⟩, eq⟩ => eq ▸ clear, fun clear => ⟨_, ⟨v.size_toHand, clear⟩, rfl⟩⟩

theorem
  nodup_villainList
    (o : Observation)
  :
    o.villainList.Nodup
  :=
    (HandIterator.nodup_toList_of two_pos (by decide) _).filterMap fun _ _ _ a b =>
      (Hole.ofHand?_eq_some.mp a).symm.trans (Hole.ofHand?_eq_some.mp b)

theorem
  toFinset_villainList
    (o : Observation)
  :
    o.villainList.toFinset = o.villains
  :=
    by
    ext v
    simp [villains, mem_villainList]

theorem
  card_villains
    (o : Observation)
  :
    o.villains.card = (52 - o.toHand.size).choose 2
  :=
    by
    have image :
        o.villains.image (Hand.toFinset ∘ Hole.toHand)
          = o.toHand.toFinsetᶜ.powersetCard 2 := by
      ext s
      simp only [
        villains,
        Finset.mem_image,
        Finset.mem_filter,
        Finset.mem_univ,
        true_and,
        Finset.mem_powersetCard,
        Function.comp_apply,
        Finset.subset_compl_iff_disjoint_right
      ]
      constructor
      · rintro ⟨v, clear, rfl⟩
        exact ⟨clear, v.size_toHand⟩
      · rintro ⟨clear, card⟩
        have back : (Hand.ofFinset s).toFinset = s := Hand.equivFinset.right_inv s
        refine ⟨Hole.equivHand.symm ⟨Hand.ofFinset s, by rw [Hand.size, back, card]⟩, ?_, back⟩
        change Disjoint (Hand.ofFinset s).toFinset _
        rwa [back]
    rw [
      ← Finset.card_image_of_injective _ (Hand.toFinset_injective.comp Hole.toHand_injective),
      image,
      Finset.card_powersetCard,
      ← Hand.toFinset_complement,
      ← Hand.size,
      Hand.size_complement
    ]

/-- Every opposing pocket on the same board: the engine's `observation.opponents()`. -/
def
  opponents
    (o : Observation)
  :
    List Observation
  :=
    o.villainList.filterMap (ofHole? · o.board)

/-- Reads `"AsKh~Td9c2s"`, pocket then board. -/
def
  parse?
    (s : String)
  :
    Option Observation
  :=
    match s.splitOn "~" with
    | [pocket       ] => do ofHands? (← Hand.parse? pocket) .empty
    | [pocket, board] => do ofHands? (← Hand.parse? pocket) (← Hand.parse? board)
    | _ => none

/-- A pocket before the flop. -/
instance
  :
    Inhabited Observation
  :=
    ⟨⟨default, .empty, by
      simp
      rfl,
      by
        rw [← Bool.not_eq_true, Hand.overlaps_iff, Hand.toFinset_empty, not_not]
        exact Finset.disjoint_empty_right _⟩⟩

instance
  :
    ToString Observation
  :=
    ⟨fun o => s!"{o.pocket}~{o.board}"⟩

instance
  :
    Repr Observation
  :=
    ⟨fun o _ => toString o⟩

end Observation
end Nlhe
