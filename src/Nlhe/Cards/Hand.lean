import Nlhe.Cards.Card

namespace Nlhe

/-- An unordered set of cards, laid out as one machine word: bit `Card.index` is set exactly
when the card is in the hand. The layout is private. Outside this file a hand is known only by
`contains`, and two hands with the same cards are equal (`Hand.ext`). -/
structure Hand where
  private mk ::
  private bits : UInt64
  private small : bits.toNat < 2 ^ 52

namespace Hand

/-- The word with only bit `i` set. -/
private def bit (i : Fin 52) : UInt64 := 1 <<< i.val.toUInt64

private theorem bit_toNat : ∀ i : Fin 52, (bit i).toNat = 2 ^ i.val := by decide

/-- All fifty-two bits. -/
private def deck : UInt64 := 0xFFFFFFFFFFFFF

private theorem deck_toNat : deck.toNat = 2 ^ 52 - 1 := by decide

instance : DecidableEq Hand := fun a b =>
  if same : a.bits = b.bits then isTrue (by cases a; cases b; simp_all) else isFalse fun eq => same (eq ▸ rfl)

def empty : Hand := ⟨0, by decide⟩

def full : Hand := ⟨deck, by decide⟩

def ofCard (c : Card) : Hand := ⟨bit c.index, by rw [bit_toNat]; exact Nat.pow_lt_pow_right (by decide) c.index.isLt⟩

def union (a b : Hand) : Hand := ⟨a.bits ||| b.bits, by rw [UInt64.toNat_or]; exact Nat.or_lt_two_pow a.small b.small⟩

def inter (a b : Hand) : Hand :=
  ⟨a.bits &&& b.bits, by rw [UInt64.toNat_and]; exact Nat.lt_of_le_of_lt Nat.and_le_left a.small⟩

def complement (h : Hand) : Hand :=
  ⟨h.bits ^^^ deck, by
    rw [UInt64.toNat_xor, deck_toNat]
    exact Nat.xor_lt_two_pow h.small (by decide)⟩

def contains (h : Hand) (c : Card) : Bool := h.bits.toNat.testBit c.index.val

def disjoint (a b : Hand) : Bool := a.bits &&& b.bits == 0

def subset (a b : Hand) : Bool := a.bits &&& b.bits == a.bits

def remove (h : Hand) (c : Card) : Hand := h.inter (ofCard c).complement

def ofList (cards : List Card) : Hand := cards.foldl (fun h c => h.union (ofCard c)) empty

/-- The cards, low to high. -/
def cards (h : Hand) : List Card :=
  (List.range 52).filterMap fun i => if lt : i < 52 then (if h.contains (Card.ofIndex ⟨i, lt⟩) then some (Card.ofIndex ⟨i, lt⟩) else none) else none

def size (h : Hand) : Nat := h.cards.length

/-- The cards of one suit. -/
def suited (h : Hand) (suit : Suit) : Hand := ofList (h.cards.filter (·.suit = suit))

/-- How many cards of one rank. -/
def count (h : Hand) (r : Rank) : Nat := h.cards.countP (·.rank = r)

/-- Suits collapsed away: a 13-bit mask of the ranks present. -/
def ranks (h : Hand) : Nat := h.cards.foldl (fun m c => m ||| c.rank.bit) 0

@[simp] theorem contains_empty (c : Card) : empty.contains c = false := by simp [contains, empty]

@[simp] theorem contains_full (c : Card) : full.contains c = true := by
  simp only [contains, full, deck_toNat, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true c.index.isLt

@[simp] theorem contains_ofCard (c d : Card) : (ofCard c).contains d = decide (c = d) := by
  simp only [contains, ofCard, bit_toNat, Nat.testBit_two_pow]
  by_cases same : c = d
  · simp [same]
  · have : c.index.val ≠ d.index.val := fun eq => same (Card.index_injective (Fin.ext eq))
    simp [same, this]

@[simp] theorem contains_union (a b : Hand) (c : Card) : (a.union b).contains c = (a.contains c || b.contains c) := by
  simp [contains, union]

@[simp] theorem contains_inter (a b : Hand) (c : Card) : (a.inter b).contains c = (a.contains c && b.contains c) := by
  simp [contains, inter]

@[simp] theorem contains_complement (h : Hand) (c : Card) : h.complement.contains c = !h.contains c := by
  have := c.index.isLt
  simp only [contains, complement, UInt64.toNat_xor, deck_toNat, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, this,
    decide_true, Bool.xor_true]

@[simp] theorem contains_remove (h : Hand) (c d : Card) : (h.remove c).contains d = (h.contains d && !decide (c = d)) := by
  simp [remove]

/-- A hand is its cards: two hands holding the same cards are the same hand. -/
theorem ext {a b : Hand} (same : ∀ c, a.contains c = b.contains c) : a = b := by
  have bits : a.bits = b.bits := by
    apply UInt64.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases lt : i < 52
    · have := same (Card.ofIndex ⟨i, lt⟩)
      simpa [contains, Card.index_ofIndex] using this
    · have wide : 2 ^ 52 ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt lt)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le a.small wide),
        Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le b.small wide)]
  cases a; cases b; simp_all

/-- Listing a hand lists exactly the cards it contains. -/
theorem mem_cards (h : Hand) (c : Card) : c ∈ h.cards ↔ h.contains c = true := by
  simp only [cards, List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨i, lt, found⟩
    simp only [lt, ↓reduceDIte] at found
    split at found
    · next yes => cases found; exact yes
    · cases found
  · intro yes
    refine ⟨c.index.val, c.index.isLt, ?_⟩
    simp [c.index.isLt, Card.ofIndex_index, yes]

def parse? (s : String) : Option Hand := (Card.parseAll? s).map ofList

instance : Inhabited Hand := ⟨empty⟩

instance : ToString Hand := ⟨fun h => String.join (h.cards.map toString)⟩

instance : Repr Hand := ⟨fun h _ => toString h⟩

end Hand
end Nlhe
