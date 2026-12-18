import Nlhe.Cards.Rank
import Nlhe.Cards.Rank.Mask

namespace Nlhe

/-- Tie-breaking cards as the engine's `u16`: a 13-bit rank set, bit `r` for rank `r`, so comparing
them as numbers compares kickers high card first. Its model is the number below `2 ^ 13`. -/
structure
  Kickers
  where
    private ofBits ::
    private bits  : UInt16
    private small : bits.toNat < 8192

namespace Kickers

/-- The rank set as a number. -/
def
  toNat
    (k : Kickers)
  :
    Nat
  :=
    k.bits.toNat

theorem
  toNat_lt
    (k : Kickers)
  :
    k.toNat < 8192
  :=
    k.small

/-- The rank set with these bits, the 13 low ones. -/
def
  ofNat
    (x : Nat)
  :
    Kickers
  :=
    ⟨UInt16.ofNat (x % 8192), by
      rw [
        UInt16.toNat_ofNat',
        Nat.mod_eq_of_lt (by
          have := Nat.mod_lt x (show 8192 > 0 by decide)
          omega)
      ]
      exact Nat.mod_lt _ (by decide)⟩

@[simp]
theorem
  toNat_ofNat
    (x : Nat)
  :
    (ofNat x).toNat = x % 8192
  :=
    by
    simp only [toNat, ofNat, UInt16.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by
      have := Nat.mod_lt x (show 8192 > 0 by decide)
      omega)

theorem
  toNat_injective
  :
    Function.Injective toNat
  :=
    fun ⟨a, _⟩ ⟨b, _⟩ same => by
      simp only [toNat] at same
      cases UInt16.toNat_inj.mp same
      rfl

@[simp]
theorem
  ofNat_toNat
    (k : Kickers)
  :
    ofNat k.toNat = k
  :=
    toNat_injective (by rw [toNat_ofNat, Nat.mod_eq_of_lt k.toNat_lt])

instance
  :
    DecidableEq Kickers
  :=
    fun a b => decidable_of_iff (a.bits = b.bits) ⟨fun h => by
      obtain ⟨_, _⟩ := a
      obtain ⟨_, _⟩ := b
      simp only at h
      subst h
      rfl, fun h => h ▸ rfl⟩

/-- Kickers are the numbers below `2 ^ 13`. -/
def
  equivFin
  :
    Kickers ≃ Fin 8192
  where
    toFun k := ⟨k.toNat, k.toNat_lt⟩
    invFun i := ofNat i.val
    left_inv := ofNat_toNat
    right_inv i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])

def
  empty
  :
    Kickers
  :=
    ofNat 0

def
  contains
    (k : Kickers)
    (r : Rank)
  :
    Bool
  :=
    k.toNat.testBit r.toFin.val

def
  ranks
    (k : Kickers)
  :
    List Rank
  :=
    Rank.all.toList.filter k.contains

def
  ofRanks
    (ranks : List Rank)
  :
    Kickers
  :=
    ofNat (ranks.foldl (fun m r => m ||| r.bit) 0)

instance
  :
    Inhabited Kickers
  :=
    ⟨empty⟩

instance
  :
    Repr Kickers
  :=
    ⟨fun k _ => repr k.toNat⟩

end Kickers
end Nlhe
