import Nlhe.Info.Live
import Nlhe.Info.Live.Finset

namespace Nlhe

namespace Live

/-- The engine's `FromIterator<Position>`: positions sixteen and past do not fit and are left
out. -/
def
  ofList
    (positions : List Nat)
  :
    Live
  :=
    ⟨positions.foldl (fun mask p => if p < 16 then mask ||| (1 <<< p.toUInt16) else mask) 0⟩

private theorem
  toNat_one_shiftLeft
    {p     : Nat}
    (small : p < 16)
  :
    ((1 : UInt16) <<< p.toUInt16).toNat = 2 ^ p
  :=
    by
    have table : ∀ q : Fin 16, ((1 : UInt16) <<< q.val.toUInt16).toNat = 2 ^ q.val := by decide
    exact table ⟨p, small⟩

/-- One step of the fold sets bit `p`, if it fits. -/
private theorem
  testBit_step
    (mask : UInt16)
    (p    : Nat)
    (q    : Nat)
  :
    (if p < 16 then mask ||| (1 <<< p.toUInt16) else mask).toNat.testBit q
      = (mask.toNat.testBit q || decide (q < 16 ∧ q = p))
  :=
    by
    split
    · rename_i small
      rw [UInt16.toNat_or, Nat.testBit_or, toNat_one_shiftLeft small, Nat.testBit_two_pow]
      by_cases same : q = p
      · simp [same, small]
      · simp [Ne.symm same, same]
    · by_cases same : q = p <;> simp_all

private theorem
  testBit_foldl
    (positions : List Nat)
    (start     : UInt16)
    (q         : Nat)
  :
    (positions.foldl (fun mask p => if p < 16 then mask ||| (1 <<< p.toUInt16) else mask) start).toNat.testBit q
      = (start.toNat.testBit q || decide (q < 16 ∧ q ∈ positions))
  :=
    by
    induction positions generalizing start with
    | nil => simp
    | cons p rest ih =>
      rw [List.foldl_cons, ih, testBit_step]
      by_cases small : q < 16 <;> simp [small, Bool.or_assoc]

theorem
  contains_ofList
    (positions : List Nat)
    (p         : Nat)
  :
    (ofList positions).contains p = decide (p < 16 ∧ p ∈ positions)
  :=
    by
    simp [contains, ofList, testBit_foldl]

theorem
  toFinset_ofList
    (positions : List Nat)
  :
    (ofList positions).toFinset = (Finset.range 16).filter (· ∈ positions)
  :=
    by
    ext p
    rw [mem_toFinset, contains_ofList, Finset.mem_filter, Finset.mem_range]
    simp

end Live
end Nlhe
