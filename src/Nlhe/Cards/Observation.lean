import Nlhe.Cards.Permutation
import Nlhe.Cards.HandIterator
import Nlhe.Cards.Street
import Nlhe.Cards.Hole

namespace Nlhe

/-- What one player sees: a pocket of two cards and a board the size of some street's, none
shared. Laid out as in the engine, two `Hand` words; the invariants the engine asserts in
debug builds are carried here as proofs. -/
structure Observation where
  private mk ::
  private pocket' : Hand
  private board' : Hand
  private two : pocket'.size = 2
  private sizes : (Street.ofBoard? board'.size).isSome
  private apart : pocket'.overlaps board' = false

namespace Observation

/-- The engine's `observation.pocket()`. -/
def pocket (o : Observation) : Hand := o.pocket'

/-- The public cards: the engine's `observation.public()` (`public` is a Lean keyword). -/
def board (o : Observation) : Hand := o.board'

theorem size_pocket (o : Observation) : o.pocket.size = 2 := o.two

/-- The street the board is on: the engine's `observation.street()`. -/
def street (o : Observation) : Street := (Street.ofBoard? o.board.size).get o.sizes

theorem size_board (o : Observation) : o.board.size = o.street.nBoard :=
  (Street.nBoard_of_ofBoard? (Option.some_get o.sizes).symm).symm

theorem disjoint (o : Observation) : Disjoint o.pocket.toFinset o.board.toFinset := by
  have := o.apart
  rw [← Bool.not_eq_true, Hand.overlaps_iff, not_not] at this
  exact this

@[ext] theorem ext {a b : Observation} (pocket : a.pocket = b.pocket) (board : a.board = b.board) : a = b := by
  cases a; cases b; simp_all [Observation.pocket, Observation.board]

instance : DecidableEq Observation := fun a b =>
  if same : a.pocket = b.pocket ∧ a.board = b.board then isTrue (ext same.1 same.2)
  else isFalse fun eq => same (eq ▸ ⟨rfl, rfl⟩)

/-- The engine's `Observation::from((pocket, board))`, checking what it asserts. -/
def ofHands? (pocket board : Hand) : Option Observation :=
  if valid : pocket.size = 2 ∧ (Street.ofBoard? board.size).isSome ∧ pocket.overlaps board = false then
    some ⟨pocket, board, valid.1, valid.2.1, valid.2.2⟩
  else none

@[simp] theorem ofHands?_pocket_board (o : Observation) : ofHands? o.pocket o.board = some o := by
  simp [ofHands?, o.two, o.sizes, o.apart, Observation.pocket, Observation.board]

theorem ofHands?_some {pocket board : Hand} {o : Observation} (eq : ofHands? pocket board = some o) :
    o.pocket = pocket ∧ o.board = board := by
  unfold ofHands? at eq
  split at eq
  · cases eq; exact ⟨rfl, rfl⟩
  · cases eq

/-- Observations are a pocket of two and a board of a street's size, apart. -/
def equivHands : Observation ≃
    {x : Hand × Hand // x.1.size = 2 ∧ (Street.ofBoard? x.2.size).isSome ∧ x.1.overlaps x.2 = false} where
  toFun o := ⟨(o.pocket, o.board), o.two, o.sizes, o.apart⟩
  invFun x := ⟨x.1.1, x.1.2, x.2.1, x.2.2.1, x.2.2.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- For proofs only. -/
noncomputable instance : Fintype Observation := Fintype.ofEquiv _ equivHands.symm

/-- Every card seen: the engine's `Hand::from(observation)`. -/
def toHand (o : Observation) : Hand := o.pocket.union o.board

/-! ### Relabeling suits -/

theorem image_overlaps (p : Permutation) (a b : Hand) : (p.image a).overlaps (p.image b) = a.overlaps b := by
  apply Bool.eq_iff_iff.mpr
  rw [Hand.overlaps_iff, Hand.overlaps_iff, Permutation.toFinset_image, Permutation.toFinset_image,
    Finset.disjoint_image p.act_injective]

/-- Relabels the suits of pocket and board alike: the engine's `permutation.permute(observation)`. -/
def permute (p : Permutation) (o : Observation) : Observation :=
  ⟨p.image o.pocket, p.image o.board, by rw [Permutation.size_image]; exact o.two,
    by rw [Permutation.size_image]; exact o.sizes, by rw [image_overlaps]; exact o.apart⟩

@[simp] theorem pocket_permute (p : Permutation) (o : Observation) : (permute p o).pocket = p.image o.pocket := rfl

@[simp] theorem board_permute (p : Permutation) (o : Observation) : (permute p o).board = p.image o.board := rfl

/-- The relabelings act on observations. -/
instance : MulAction Permutation Observation where
  smul := permute
  one_smul _ := ext (Permutation.image_one _) (Permutation.image_one _)
  mul_smul _ _ _ := ext (Permutation.image_mul _ _ _) (Permutation.image_mul _ _ _)

theorem smul_def (p : Permutation) (o : Observation) : p • o = permute p o := rfl

@[simp] theorem pocket_smul (p : Permutation) (o : Observation) : (p • o).pocket = p.image o.pocket := rfl

@[simp] theorem board_smul (p : Permutation) (o : Observation) : (p • o).board = p.image o.board := rfl

/-! ### Futures -/

/-- Every next-street observation: the engine's `observation.children()`. -/
def children (o : Observation) : List Observation :=
  match o.street.next? with
  | none => []
  | some s => (HandIterator.of s.nRevealed o.toHand).toList.filterMap fun reveal =>
      ofHands? o.pocket (o.board.union reveal)

/-- Every opposing pocket on the same board: the engine's `observation.opponents()`. -/
def opponents (o : Observation) : List Observation :=
  (HandIterator.of 2 o.toHand).toList.filterMap fun hole => ofHands? hole o.board

/-- Reads `"AsKh~Td9c2s"`, pocket then board. -/
def parse? (s : String) : Option Observation :=
  match s.splitOn "~" with
  | [pocket] => do ofHands? (← Hand.parse? pocket) .empty
  | [pocket, board] => do ofHands? (← Hand.parse? pocket) (← Hand.parse? board)
  | _ => none

/-- A pocket before the flop. -/
instance : Inhabited Observation :=
  ⟨⟨(default : Hole).toHand, .empty, Hole.size_toHand _, by simp; rfl,
    by rw [← Bool.not_eq_true, Hand.overlaps_iff, Hand.toFinset_empty, not_not]
       exact Finset.disjoint_empty_right _⟩⟩

instance : ToString Observation := ⟨fun o => s!"{o.pocket}~{o.board}"⟩

instance : Repr Observation := ⟨fun o _ => toString o⟩

end Observation
end Nlhe
