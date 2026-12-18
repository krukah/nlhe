import Nlhe.Cards.HandSeq
import Nlhe.Cards.Permutation
import Nlhe.Cards.Street

namespace Nlhe

/-- The community cards, laid out as the engine's `Board(HandSeq)`: a `HandSeq`, the set as a
`Hand` word and the deal order as a `Lehmer` byte, of as many cards as a street shows. -/
structure
  Board
  where
    private ofSeq ::
    private seq   : HandSeq
    private sized : (Street.ofBoard? seq.toHand.size).isSome

namespace Board

private def
  hand
    (b : Board)
  :
    Hand
  :=
    b.seq.toHand

private theorem
  short
    {l     : List Card}
    (sized : (Street.ofBoard? l.length).isSome)
  :
    l.length ≤ 5
  :=
    by
    obtain ⟨s, eq⟩ := Option.isSome_iff_exists.mp sized
    rw [← Street.nBoard_of_ofBoard? eq]
    exact s.nBoard_le

/-- The board as a sequence of size `0`, `3`, `4` or `5` is a board. -/
private def
  ofValid
    (l     : List Card)
    (nodup : l.Nodup)
    (sized : (Street.ofBoard? l.length).isSome)
  :
    Board
  :=
    ⟨.ofList l nodup (short sized), by
      rw [← HandSeq.length_toList, HandSeq.toList_ofList]
      exact sized⟩

/-- The cards in deal order: the engine's `cards()`. -/
def
  toList
    (b : Board)
  :
    List Card
  :=
    b.seq.toList

private theorem
  toList_ofValid
    (l     : List Card)
    (nodup : l.Nodup)
    (sized : (Street.ofBoard? l.length).isSome)
  :
    (ofValid l nodup sized).toList = l
  :=
    HandSeq.toList_ofList l nodup (short sized)

private theorem
  spec
    (b : Board)
  :
    b.toList.Nodup ∧ (Street.ofBoard? b.toList.length).isSome ∧
      b.hand = .ofList b.toList
  :=
    ⟨b.seq.nodup_toList, by
      rw [toList, HandSeq.length_toList]
      exact b.sized, b.seq.toHand_eq⟩

theorem
  nodup_toList
    (b : Board)
  :
    b.toList.Nodup
  :=
    b.spec.1

theorem
  ext
    {a    : Board}
    {b    : Board}
    (same : a.toList = b.toList)
  :
    a = b
  :=
    by
    obtain ⟨a, _⟩ := a
    obtain ⟨b, _⟩ := b
    have : a = b := HandSeq.equivList.injective (Subtype.ext same)
    subst this
    rfl

/-- The board as its sequence: the engine's `HandSeq` inside. -/
def
  toSeq
    (b : Board)
  :
    HandSeq
  :=
    b.seq

/-- The deal order. -/
def
  order
    (b : Board)
  :
    Lehmer.Order b.seq.toHand.size
  :=
    b.seq.order

/-- A board is a set of a street's size and an order of it. -/
def
  equivSigma
  :
    Board ≃ Σ h : {h : Hand // (Street.ofBoard? h.size).isSome}, Lehmer.Order h.1.size
  where
    toFun b := ⟨⟨b.seq.toHand, b.sized⟩, b.seq.order⟩
    invFun x := ⟨HandSeq.equivSigma.symm ⟨⟨x.1.1, by
      obtain ⟨s, eq⟩ := Option.isSome_iff_exists.mp x.1.2
      rw [← Street.nBoard_of_ofBoard? eq]
      exact s.nBoard_le⟩, x.2⟩, x.1.2⟩
    left_inv _ := rfl
    right_inv _ := rfl

instance
  :
    DecidableEq Board
  :=
    fun a b => decidable_of_iff (a.toList = b.toList) ⟨ext, fun h => h ▸ rfl⟩

theorem
  size_hand
    (b : Board)
  :
    b.hand.size = b.toList.length
  :=
    by
    rw [hand, toList, HandSeq.length_toList]

/-- The street the board shows, read off the popcount of its word: the engine's `street()`. -/
def
  street
    (b : Board)
  :
    Street
  :=
    (Street.ofBoard? b.hand.size).get (by
      rw [size_hand]
      exact b.spec.2.1)

theorem
  street_eq
    {b  : Board}
    {s  : Street}
    (eq : Street.ofBoard? b.toList.length = some s)
  :
    b.street = s
  :=
    by
    have eq' : Street.ofBoard? b.hand.size = some s := by
      rw [size_hand]
      exact eq
    exact (Option.eq_some_iff_get_eq.mp eq').2

theorem
  length_toList
    (b : Board)
  :
    b.toList.length = b.street.nBoard
  :=
    by
    rw [← size_hand]
    exact (Street.nBoard_of_ofBoard? (Option.some_get _).symm).symm

/-- The cards in deal order, as many as the street shows. -/
def
  cards
    (b : Board)
  :
    Vector Card b.street.nBoard
  :=
    ⟨b.toList.toArray, by simpa using b.length_toList⟩

/-- The cards as a set: the engine's `Hand::from(board)`, a field read. -/
def
  toHand
    (b : Board)
  :
    Hand
  :=
    b.hand

theorem
  toHand_eq
    (b : Board)
  :
    b.toHand = .ofList b.toList
  :=
    b.spec.2.2

/-- A sequence of distinct cards a street shows: the engine's `Board::from(&[Card])`, checked. -/
def
  ofList?
    (l : List Card)
  :
    Option Board
  :=
    if h : l.Nodup ∧ (Street.ofBoard? l.length).isSome then some (ofValid l h.1 h.2) else none

theorem
  toList_ofList?
    {l  : List Card}
    {b  : Board}
    (eq : ofList? l = some b)
  :
    b.toList = l
  :=
    by
    unfold ofList? at eq
    split at eq
    · cases eq
      exact toList_ofValid _ _ _
    · cases eq

/-- Boards are the sequences of distinct cards a street shows. -/
def
  equivList
  :
    Board ≃ {l : List Card // l.Nodup ∧ (Street.ofBoard? l.length).isSome}
  where
    toFun b := ⟨b.toList, b.nodup_toList, b.spec.2.1⟩
    invFun l := ofValid l.val l.property.1 l.property.2
    left_inv _ := ext (toList_ofValid _ _ _)
    right_inv _ := Subtype.ext (toList_ofValid _ _ _)

def
  empty
  :
    Board
  :=
    ofValid [] List.nodup_nil rfl

@[simp]
theorem
  toList_empty
  :
    empty.toList = []
  :=
    toList_ofValid _ _ _

/-- Cards dealt on in the order given: the engine's `deal`, checked. -/
def
  deal?
    (b     : Board)
    (cards : List Card)
  :
    Option Board
  :=
    ofList? (b.toList ++ cards)

/-- The board after dealing `cards`, if they are new and the next street takes exactly that
many. -/
def
  advance?
    (b     : Board)
    (cards : Hand)
  :
    Option Board
  :=
    match b.street.next? with
    | none => none
    | some s => if cards.size = s.nRevealed then b.deal? cards.cards else none

/-- A deal of new cards of the right size advances the board to the next street. -/
theorem
  advance?_some
    {b     : Board}
    {cards : Hand}
    (fits  : (b.street.next?.any fun s => cards.size == s.nRevealed) = true)
    (fresh : b.toHand.overlaps cards = false)
  :
    ∃ b', b.advance? cards = some b' ∧ b.street.next? = some b'.street
  :=
    by
    unfold advance?
    split
    · next hs => simp [hs] at fits
    · next s hs =>
      rw [hs, Option.any_some, beq_iff_eq] at fits
      simp only [fits, ↓reduceIte]
      have apart : Disjoint b.toHand.toFinset cards.toFinset :=
        not_not.mp ((Hand.overlaps_iff _ _).not.mp (by
          rw [fresh]
          decide))
      have disjoint : ∀ c ∈ b.toList, c ∉ cards.cards := fun c here there => by
        rw [toHand_eq, Hand.toFinset_ofList, ← Hand.toFinset_cards] at apart
        exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr here) (List.mem_toFinset.mpr there)
      have length : (b.toList ++ cards.cards).length = s.nBoard := by
        rw [
          List.length_append,
          b.length_toList,
          Hand.length_cards,
          fits,
          Street.nBoard_next hs
        ]
      have sized : Street.ofBoard? (b.toList ++ cards.cards).length = some s := by
        rw [length, Street.ofBoard?_nBoard]
      have nodup : (b.toList ++ cards.cards).Nodup :=
        List.nodup_append.mpr ⟨b.nodup_toList, Hand.nodup_cards _,
          fun c here d there same => disjoint c here (same ▸ there)⟩
      have some : (Street.ofBoard? (b.toList ++ cards.cards).length).isSome := by
        rw [sized]
        rfl
      refine ⟨ofValid _ nodup some, ?_, ?_⟩
      · unfold deal? ofList?
        split
        · rfl
        · next no => exact absurd ⟨nodup, some⟩ no
      · rw [
          hs,
          street_eq (by
            rw [toList_ofValid]
            exact sized)
        ]

private theorem
  sized_take
    (b : Board)
    (s : Street)
  :
    (Street.ofBoard? (b.toList.take s.nBoard).length).isSome
  :=
    by
    rw [List.length_take, b.length_toList]
    rcases le_total s.nBoard b.street.nBoard with le | le
    · rw [min_eq_left le, Street.ofBoard?_nBoard]
      rfl
    · rw [min_eq_right le, Street.ofBoard?_nBoard]
      rfl

/-- An advance adds exactly the cards dealt. -/
theorem
  toHand_advance?
    {b     : Board}
    {b'    : Board}
    {cards : Hand}
    (eq    : b.advance? cards = some b')
  :
    b'.toHand = b.toHand.union cards
  :=
    by
    unfold advance? deal? at eq
    split at eq
    · cases eq
    · split at eq
      · rw [toHand_eq, toList_ofList? eq, toHand_eq]
        apply Hand.toFinset_injective
        simp [Hand.toFinset_ofList, Hand.toFinset_union, Hand.toFinset_cards]
      · cases eq

/-- The board as it stood on street `s`, or as it is if it has not reached `s`: the engine's
`upto`. -/
def
  upto
    (b : Board)
    (s : Street)
  :
    Board
  :=
    ofValid _ (b.nodup_toList.sublist (List.take_sublist _ _)) (b.sized_take s)

@[simp]
theorem
  toList_upto
    (b : Board)
    (s : Street)
  :
    (b.upto s).toList = b.toList.take s.nBoard
  :=
    toList_ofValid _ _ _

/-- The cards of a list, as a set, cover those of any sublist. -/
private theorem
  toFinset_ofList_mono
    {l   : List Card}
    {m   : List Card}
    (sub : ∀ c ∈ l, c ∈ m)
  :
    (Hand.ofList l).toFinset ⊆ (Hand.ofList m).toFinset
  :=
    by
    intro c
    simpa using sub c

/-- Dealt on to street `s` from the lowest cards of `pool`, or cut back to `s`. -/
def
  fill
    (b      : Board)
    (s      : Street)
    (pool   : Hand)
    (fresh  : b.toHand.overlaps pool = false)
    (enough : s.nBoard ≤ b.street.nBoard + pool.size)
  :
    Board
  :=
    if behind : b.street.nBoard ≤ s.nBoard then
      ofValid (b.toList ++ pool.cards.take (s.nBoard - b.street.nBoard))
        (List.nodup_append.mpr ⟨b.nodup_toList, (Hand.nodup_cards _).sublist (List.take_sublist _ _),
          fun c here d there same => by
            have apart : Disjoint b.toHand.toFinset pool.toFinset :=
              not_not.mp ((Hand.overlaps_iff _ _).not.mp (by
                rw [fresh]
                decide))
            rw [toHand_eq, Hand.toFinset_ofList, ← Hand.toFinset_cards] at apart
            exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr here)
              (List.mem_toFinset.mpr (same ▸ List.mem_of_mem_take there))⟩)
        (by
          rw [
            List.length_append,
            List.length_take,
            Hand.length_cards,
            b.length_toList,
            min_eq_left (by omega),
            show b.street.nBoard + (s.nBoard - b.street.nBoard) = s.nBoard by omega,
            Street.ofBoard?_nBoard
          ]
          rfl)
    else b.upto s

/-- A fill holds only the board's cards and the pool's. -/
theorem
  toFinset_fill_subset
    (b    : Board)
    (s    : Street)
    (pool : Hand)
    (fresh)
    (enough)
  :
    (b.fill s pool fresh enough).toHand.toFinset ⊆ b.toHand.toFinset ∪ pool.toFinset
  :=
    by
    unfold fill
    split
    · rw [toHand_eq, toList_ofValid, toHand_eq, ← Hand.toFinset_cards pool]
      intro c mem
      simp only [Hand.toFinset_ofList, List.mem_toFinset, List.mem_append, Finset.mem_union] at mem ⊢
      exact mem.imp id (List.mem_of_mem_take ·)
    · rw [toHand_eq, toHand_eq, toList_upto]
      exact (toFinset_ofList_mono fun c => List.mem_of_mem_take).trans Finset.subset_union_left

theorem
  street_fill
    (b    : Board)
    (s    : Street)
    (pool : Hand)
    (fresh)
    (enough)
  :
    (b.fill s pool fresh enough).street = s
  :=
    by
    apply street_eq
    rw [← Street.ofBoard?_nBoard s]
    congr 1
    unfold fill
    split
    · rw [
        toList_ofValid,
        List.length_append,
        List.length_take,
        Hand.length_cards,
        b.length_toList,
        min_eq_left (by omega),
        show b.street.nBoard + (s.nBoard - b.street.nBoard) = s.nBoard by omega
      ]
    · rw [toList_upto, List.length_take, b.length_toList, min_eq_left (by omega)]

/-- Every card relabelled, order kept: the engine's `permute_by` on a board. -/
def
  permute
    (p : Permutation)
    (b : Board)
  :
    Board
  :=
    ofValid (b.toList.map p.act) ((List.nodup_map_iff p.act_injective).mpr b.nodup_toList)
      (by
        rw [List.length_map]
        exact b.spec.2.1)

@[simp]
theorem
  toList_permute
    (p : Permutation)
    (b : Board)
  :
    (b.permute p).toList = b.toList.map p.act
  :=
    toList_ofValid _ _ _

theorem
  toHand_permute
    (p : Permutation)
    (b : Board)
  :
    (b.permute p).toHand = p.image b.toHand
  :=
    by
    apply Hand.toFinset_injective
    rw [
      toHand_eq,
      toHand_eq,
      toList_permute,
      Permutation.toFinset_image,
      Hand.toFinset_ofList,
      Hand.toFinset_ofList
    ]
    ext c
    simp

/-- The same cards in another order of the same length. -/
def
  reorder
    (b    : Board)
    (l    : List Card)
    (perm : l.Perm b.toList)
  :
    Board
  :=
    ofValid l (perm.nodup_iff.mpr b.nodup_toList) (by
      rw [perm.length_eq]
      exact b.spec.2.1)

theorem
  toHand_reorder
    (b    : Board)
    (l    : List Card)
    (perm : l.Perm b.toList)
  :
    (b.reorder l perm).toHand = b.toHand
  :=
    by
    apply Hand.toFinset_injective
    rw [
      toHand_eq,
      toHand_eq,
      reorder,
      toList_ofValid,
      Hand.toFinset_ofList,
      Hand.toFinset_ofList
    ]
    exact List.toFinset_eq_of_perm _ _ perm

/-- Each street's cards low to high, streets in order: only the flop has more than one. -/
def
  sortStreets
    (b : Board)
  :
    Board
  :=
    b.reorder ((b.toList.take 3).mergeSort (fun x y => x.index ≤ y.index) ++ b.toList.drop 3)
      (((List.mergeSort_perm _ _).append_right _).trans (by rw [List.take_append_drop]))

@[simp]
theorem
  toHand_sortStreets
    (b : Board)
  :
    b.sortStreets.toHand = b.toHand
  :=
    toHand_reorder _ _ _

theorem
  sized_toHand
    (b : Board)
  :
    (Street.ofBoard? b.toHand.size).isSome
  :=
    by
    rw [toHand, size_hand]
    exact b.spec.2.1

/-- The board with its last street taken back: the engine's `undeal`. -/
def
  undeal
    (b : Board)
  :
    Board
  :=
    b.upto (b.street.prev?.getD .pref)

/-- Whether this board continues `earlier`, the same cards in the same order as far as it runs: the
engine's `extends`. -/
def
  continues
    (b       : Board)
    (earlier : Board)
  :
    Bool
  :=
    earlier.street.toNat ≤ b.street.toNat && earlier.toList.isPrefixOf b.toList

instance
  :
    ToString Board
  :=
    ⟨fun b => " ".intercalate (b.toList.map toString)⟩

instance
  :
    Repr Board
  :=
    ⟨fun b _ => toString b⟩

instance
  :
    Inhabited Board
  :=
    ⟨empty⟩

end Board
end Nlhe
