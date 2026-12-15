import Nlhe.Cards.Lehmer
import Nlhe.Cards.Street

namespace Nlhe

/-- The community cards, laid out as the engine's `Board(HandSeq)`: the set as a `Hand` word and
the deal order as a `Lehmer` byte. Its model is the sequence dealt: no card twice, and as many as
a street shows. -/
structure Board where
  private ofParts ::
  private hand : Hand
  private perm : Lehmer
  private valid : ∃ l : List Card
    , l.Nodup
    ∧ (Street.ofBoard? l.length).isSome
    ∧ hand = .ofList l
    ∧ perm = .of     l

namespace Board

/-- The board as a sequence of size `0`, `3`, `4` or `5` is a board. -/
private def ofValid (l : List Card) (nodup : l.Nodup) (sized : (Street.ofBoard? l.length).isSome) : Board :=
  ⟨.ofList l, .of l, l, nodup, sized, rfl, rfl⟩

/-- The cards in deal order: the engine's `cards()`. -/
def toList (b : Board) : List Card := b.perm.arrange b.hand

private theorem short {l : List Card} (sized : (Street.ofBoard? l.length).isSome) : l.length ≤ 5 := by
  obtain ⟨s, eq⟩ := Option.isSome_iff_exists.mp sized
  rw [← Street.nBoard_of_ofBoard? eq]; exact s.nBoard_le

private theorem toList_ofValid (l : List Card) (nodup : l.Nodup) (sized : (Street.ofBoard? l.length).isSome) :
    (ofValid l nodup sized).toList = l :=
  Lehmer.arrange_of nodup (short sized)

private theorem spec (b : Board) : b.toList.Nodup ∧ (Street.ofBoard? b.toList.length).isSome ∧
    b.hand = .ofList b.toList ∧ b.perm = .of b.toList := by
  obtain ⟨hand, perm, l, nodup, sized, eh, ep⟩ := b
  have : (⟨hand, perm, l, nodup, sized, eh, ep⟩ : Board) = ofValid l nodup sized := by subst eh ep; rfl
  rw [this, toList_ofValid]
  exact ⟨nodup, sized, rfl, rfl⟩

theorem nodup_toList (b : Board) : b.toList.Nodup := b.spec.1

theorem ext {a b : Board} (same : a.toList = b.toList) : a = b := by
  obtain ⟨-, -, ha, pa⟩ := a.spec
  obtain ⟨-, -, hb, pb⟩ := b.spec
  obtain ⟨_, _, _⟩ := a; obtain ⟨_, _, _⟩ := b
  simp only at ha pa hb pb
  simp only [ofParts.injEq]
  exact ⟨by rw [ha, hb, same], by rw [pa, pb, same]⟩

instance : DecidableEq Board := fun a b => decidable_of_iff (a.toList = b.toList) ⟨ext, fun h => h ▸ rfl⟩

theorem size_hand (b : Board) : b.hand.size = b.toList.length := by
  rw [b.spec.2.2.1, ← Hand.length_cards, ← (Lehmer.perm_cards b.nodup_toList).length_eq]

/-- The street the board shows, read off the popcount of its word: the engine's `street()`. -/
def street (b : Board) : Street := (Street.ofBoard? b.hand.size).get (by rw [size_hand]; exact b.spec.2.1)

theorem street_eq {b : Board} {s : Street} (eq : Street.ofBoard? b.toList.length = some s) : b.street = s := by
  have eq' : Street.ofBoard? b.hand.size = some s := by rw [size_hand]; exact eq
  exact (Option.eq_some_iff_get_eq.mp eq').2

theorem length_toList (b : Board) : b.toList.length = b.street.nBoard := by
  rw [← size_hand]; exact (Street.nBoard_of_ofBoard? (Option.some_get _).symm).symm

/-- The cards in deal order, as many as the street shows. -/
def cards (b : Board) : Vector Card b.street.nBoard := ⟨b.toList.toArray, by simpa using b.length_toList⟩

/-- The cards as a set: the engine's `Hand::from(board)`, a field read. -/
def toHand (b : Board) : Hand := b.hand

theorem toHand_eq (b : Board) : b.toHand = .ofList b.toList := b.spec.2.2.1

/-- A sequence of distinct cards a street shows: the engine's `Board::from(&[Card])`, checked. -/
def ofList? (l : List Card) : Option Board :=
  if h : l.Nodup ∧ (Street.ofBoard? l.length).isSome then some (ofValid l h.1 h.2) else none

theorem toList_ofList? {l : List Card} {b : Board} (eq : ofList? l = some b) : b.toList = l := by
  unfold ofList? at eq
  split at eq
  · cases eq; exact toList_ofValid _ _ _
  · cases eq

/-- Boards are the sequences of distinct cards a street shows. -/
def equivList : Board ≃ {l : List Card // l.Nodup ∧ (Street.ofBoard? l.length).isSome} where
  toFun b := ⟨b.toList, b.nodup_toList, b.spec.2.1⟩
  invFun l := ofValid l.val l.property.1 l.property.2
  left_inv _ := ext (toList_ofValid _ _ _)
  right_inv _ := Subtype.ext (toList_ofValid _ _ _)

def empty : Board := ofValid [] List.nodup_nil rfl

@[simp] theorem toList_empty : empty.toList = [] := toList_ofValid _ _ _

/-- Cards dealt on in the order given: the engine's `deal`, checked. -/
def deal? (b : Board) (cards : List Card) : Option Board := ofList? (b.toList ++ cards)

/-- The board after dealing `cards`, if they are new and the next street takes exactly that
many. -/
def advance? (b : Board) (cards : Hand) : Option Board :=
  match b.street.next? with
  | none => none
  | some s => if cards.size = s.nRevealed then b.deal? cards.cards else none

/-- A deal of new cards of the right size advances the board to the next street. -/
theorem advance?_some {b : Board} {cards : Hand}
    (fits : (b.street.next?.any fun s => cards.size == s.nRevealed) = true)
    (fresh : b.toHand.overlaps cards = false) :
    ∃ b', b.advance? cards = some b' ∧ b.street.next? = some b'.street := by
  unfold advance?
  split
  · next hs => simp [hs] at fits
  · next s hs =>
    rw [hs, Option.any_some, beq_iff_eq] at fits
    simp only [fits, ↓reduceIte]
    have apart : Disjoint b.toHand.toFinset cards.toFinset :=
      not_not.mp ((Hand.overlaps_iff _ _).not.mp (by rw [fresh]; decide))
    have disjoint : ∀ c ∈ b.toList, c ∉ cards.cards := fun c here there => by
      rw [toHand_eq, Hand.toFinset_ofList, ← Hand.toFinset_cards] at apart
      exact Finset.disjoint_left.mp apart (List.mem_toFinset.mpr here) (List.mem_toFinset.mpr there)
    have length : (b.toList ++ cards.cards).length = s.nBoard := by
      rw [List.length_append, b.length_toList, Hand.length_cards, fits, Street.nBoard_next hs]
    have sized : Street.ofBoard? (b.toList ++ cards.cards).length = some s := by
      rw [length, Street.ofBoard?_nBoard]
    have nodup : (b.toList ++ cards.cards).Nodup :=
      List.nodup_append.mpr ⟨b.nodup_toList, Hand.nodup_cards _,
        fun c here d there same => disjoint c here (same ▸ there)⟩
    have some : (Street.ofBoard? (b.toList ++ cards.cards).length).isSome := by rw [sized]; rfl
    refine ⟨ofValid _ nodup some, ?_, ?_⟩
    · unfold deal? ofList?
      split
      · rfl
      · next no => exact absurd ⟨nodup, some⟩ no
    · rw [hs, street_eq (by rw [toList_ofValid]; exact sized)]

/-- The board as it stood on street `s`, or as it is if it has not reached `s`: the engine's
`upto`. -/
def upto (b : Board) (s : Street) : Board :=
  (ofList? (b.toList.take s.nBoard)).getD b

/-- The board with its last street taken back: the engine's `undeal`. -/
def undeal (b : Board) : Board := b.upto (b.street.prev?.getD .pref)

/-- Whether this board continues `earlier`, the same cards in the same order as far as it runs: the
engine's `extends`. -/
def continues (b earlier : Board) : Bool := earlier.street.toNat ≤ b.street.toNat && earlier.toList.isPrefixOf b.toList

instance : ToString Board := ⟨fun b => " ".intercalate (b.toList.map toString)⟩

instance : Repr Board := ⟨fun b _ => toString b⟩

instance : Inhabited Board := ⟨empty⟩

end Board
end Nlhe
