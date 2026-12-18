import Nlhe.Cards.Hand

namespace Nlhe

namespace Hand

/-! ### The model -/

/-- The cards in the hand. -/
def
  toFinset
    (h : Hand)
  :
    Finset Card
  :=
    Finset.univ.filter fun c => h.contains c

@[simp]
theorem
  mem_toFinset
    {h : Hand}
    {c : Card}
  :
    c ∈ h.toFinset ↔ h.contains c = true
  :=
    by
    simp [toFinset]

theorem
  toFinset_injective
  :
    Function.Injective toFinset
  :=
    fun a b same =>
      ext fun c => Bool.eq_iff_iff.mpr (by rw [← mem_toFinset, ← mem_toFinset, same])

def
  empty
  :
    Hand
  :=
    ⟨0, by decide⟩

def
  ofCard
    (c : Card)
  :
    Hand
  :=
    ⟨bit c.index, by
      rw [bit_toNat]
      exact Nat.pow_lt_pow_right (by decide) c.index.isLt⟩

/-- Union: the engine's `Hand::or`, and its `+`. -/
def
  union
    (a : Hand)
    (b : Hand)
  :
    Hand
  :=
    ⟨a.bits ||| b.bits, by
      rw [UInt64.toNat_or]
      exact Nat.or_lt_two_pow a.small b.small⟩

@[simp]
theorem
  contains_empty
    (c : Card)
  :
    empty.contains c = false
  :=
    by
    simp [contains_eq, empty]

@[simp]
theorem
  contains_ofCard
    (c : Card)
    (d : Card)
  :
    (ofCard c).contains d = decide (c = d)
  :=
    by
    simp only [contains_eq, ofCard, bit_toNat, Nat.testBit_two_pow]
    by_cases same : c = d
    · simp [same]
    · have : c.index.val ≠ d.index.val := fun eq => same (Card.index_injective (Fin.ext eq))
      simp [same, this]

@[simp]
theorem
  contains_union
    (a   : Hand)
    (b   : Hand)
    (c   : Card)
  :
    (a.union b).contains c = (a.contains c || b.contains c)
  :=
    by
    simp [contains_eq, union]

/-- Collects cards: the engine's `FromIterator<Card>`. -/
def
  ofList
    (cards : List Card)
  :
    Hand
  :=
    cards.foldl (fun h c => h.union (ofCard c)) empty

@[simp]
theorem
  contains_ofList
    (cards : List Card)
    (c     : Card)
  :
    (ofList cards).contains c = decide (c ∈ cards)
  :=
    by
    suffices ∀ h : Hand,
        (cards.foldl (fun h c => h.union (ofCard c)) h).contains c = (h.contains c || decide (c ∈ cards)) by
      simpa [ofList] using this empty
    induction cards with
    | nil => simp
    | cons d rest ih =>
      intro h
      rw [List.foldl_cons, ih]
      by_cases same : c = d
      · subst same
        simp
      · simp [same, Ne.symm same]

def
  ofFinset
    (s : Finset Card)
  :
    Hand
  :=
    ofList ((List.finRange 52).map Card.ofIndex |>.filter (· ∈ s))

@[simp]
theorem
  contains_ofFinset
    (s : Finset Card)
    (c : Card)
  :
    (ofFinset s).contains c = decide (c ∈ s)
  :=
    by
    simp only [
      ofFinset,
      contains_ofList,
      List.mem_filter,
      List.mem_map,
      List.mem_finRange,
      true_and,
      decide_eq_true_eq
    ]
    exact decide_eq_decide.mpr
      ⟨fun ⟨_, mem⟩ => by simpa using mem, fun mem => ⟨⟨c.index, Card.ofIndex_index c⟩, by simpa using mem⟩⟩

/-- Hands are sets of cards. -/
def
  equivFinset
  :
    Hand ≃ Finset Card
  where
    toFun  := toFinset
    invFun := ofFinset
    left_inv h := ext fun c => by simp
    right_inv s := Finset.ext fun c => by simp

/-- For proofs only: there are 2^52 hands. -/
noncomputable instance
  :
    Fintype Hand
  :=
    Fintype.ofEquiv _ equivFinset.symm

@[simp]
theorem
  toFinset_empty
  :
    empty.toFinset = ∅
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_ofCard
    (c : Card)
  :
    (ofCard c).toFinset = {c}
  :=
    by
      ext
      simp [eq_comm]

@[simp]
theorem
  toFinset_union
    (a : Hand)
    (b : Hand)
  :
    (a.union b).toFinset = a.toFinset ∪ b.toFinset
  :=
    by
      ext
      simp

@[simp]
theorem
  toFinset_ofList
    (cards : List Card)
  :
    (ofList cards).toFinset = cards.toFinset
  :=
    by
      ext
      simp

end Hand
end Nlhe
