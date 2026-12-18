import Nlhe.Info.Live

namespace Nlhe

namespace Live

/-- The positions in, as a set. -/
def
  toFinset
    (l : Live)
  :
    Finset Nat
  :=
    l.seats.toFinset

theorem
  mem_toFinset
    {l : Live}
    {p : Nat}
  :
    p ∈ l.toFinset ↔ l.contains p = true
  :=
    by
    rw [toFinset, List.mem_toFinset, mem_seats]

theorem
  toFinset_injective
  :
    Function.Injective toFinset
  :=
    by
    intro ⟨a⟩ ⟨b⟩ same
    simp only [ofMask.injEq]
    apply UInt16.toNat_inj.mp
    apply Nat.eq_of_testBit_eq
    intro p
    have := congrArg (p ∈ ·) same
    simp only [mem_toFinset, contains, eq_iff_iff] at this
    exact Bool.eq_iff_iff.mpr this

@[ext]
theorem
  ext
    {a    : Live}
    {b    : Live}
    (same : ∀ p, a.contains p = b.contains p)
  :
    a = b
  :=
    toFinset_injective (Finset.ext fun p => by rw [mem_toFinset, mem_toFinset, same])

theorem
  count_eq_card
    (l : Live)
  :
    l.count = l.toFinset.card
  :=
    (List.toFinset_card_of_nodup (List.nodup_range.filter _)).symm

end Live
end Nlhe
