import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.DeriveFintype
import Nlhe.Betting.Action
import Nlhe.Betting.Regime
import Nlhe.Betting.Shape

namespace Nlhe

/-- An abstract transition, as the engine's byte. -/
structure
  Edge
  where
    ofByte ::
    byte  : UInt8
    valid : 1 ≤ byte.toNat ∧ byte.toNat < 20

namespace Edge

/-- The edge of a shape. -/
def
  ofShape
    (s : Shape)
  :
    Edge
  :=
    ⟨UInt8.ofNat s.code.val, by
      have := s.code_pos
      have := s.code.isLt
      simp only [UInt8.toNat_ofNat']
      rw [Nat.mod_eq_of_lt (by omega)]
      omega⟩

/-- The byte, as a slot code. -/
def
  code
    (e : Edge)
  :
    Fin 20
  :=
    ⟨e.byte.toNat, e.valid.2⟩

theorem
  code_ofShape
    (s : Shape)
  :
    (ofShape s).code = s.code
  :=
    by
    have := s.code.isLt
    exact Fin.ext (by simp [code, ofShape, Nat.mod_eq_of_lt (by omega : s.code.val < 256)])

theorem
  code_injective
  :
    Function.Injective code
  :=
    by
    intro ⟨a, _⟩ ⟨b, _⟩ h
    simp only [code, Fin.mk.injEq] at h
    simp only [ofByte.injEq]
    exact UInt8.toNat_inj.mp h

theorem
  isSome_ofCode?
    (e : Edge)
  :
    (Shape.ofCode? e.code.val).isSome
  :=
    by
    have := Shape.code_ofCode? e.code e.valid.1
    cases h : Shape.ofCode? e.code.val <;> simp_all

/-- What the edge stands for. -/
def
  shape
    (e : Edge)
  :
    Shape
  :=
    (Shape.ofCode? e.code.val).get e.isSome_ofCode?

theorem
  code_shape
    (e : Edge)
  :
    e.shape.code = e.code
  :=
    by
    obtain ⟨s, found, coded⟩ := Option.map_eq_some_iff.mp (Shape.code_ofCode? e.code e.valid.1)
    have mem : Shape.ofCode? e.code.val = some e.shape := Option.some_get e.isSome_ofCode? |>.symm
    rw [mem, Option.some.injEq] at found
    rw [found, coded]

theorem
  shape_ofShape
    (s : Shape)
  :
    (ofShape s).shape = s
  :=
    Shape.code_injective (by rw [code_shape, code_ofShape])

theorem
  ofShape_shape
    (e : Edge)
  :
    ofShape e.shape = e
  :=
    code_injective (by rw [code_ofShape, code_shape])

/-- Edges are their shapes. -/
def
  equivShape
  :
    Edge ≃ Shape
  where
    toFun     := shape
    invFun    := ofShape
    left_inv  := ofShape_shape
    right_inv := shape_ofShape

theorem
  ext
    {a   : Edge}
    {b   : Edge}
    (h   : a.shape = b.shape)
  :
    a = b
  :=
    equivShape.injective h

instance
  :
    DecidableEq Edge
  :=
    fun a b =>
      decidable_of_iff (a.byte = b.byte) ⟨fun h => code_injective (Fin.ext (congrArg UInt8.toNat h)),
        fun h => h ▸ rfl⟩

noncomputable instance
  :
    Fintype Edge
  :=
    Fintype.ofEquiv _ equivShape.symm

theorem
  card
  :
    Fintype.card Edge = 19
  :=
    by
    rw [Fintype.card_congr equivShape]
    rfl

def
  draw
  :
    Edge
  :=
    ofShape .draw
def
  fold
  :
    Edge
  :=
    ofShape .fold
def
  check
  :
    Edge
  :=
    ofShape .check
def
  call
  :
    Edge
  :=
    ofShape .call
def
  opening
    (i : Fin 4)
  :
    Edge
  :=
    ofShape (.opening i)
def
  raise
    (i : Fin 10)
  :
    Edge
  :=
    ofShape (.raise i)
def
  shove
  :
    Edge
  :=
    ofShape .shove

instance
  :
    Inhabited Edge
  :=
    ⟨draw⟩

instance
  :
    ToString Edge
  where
    toString e :=
      match e.shape with
      | .draw => "?" | .fold => "F" | .check => "O" | .call => "*" | .shove => "!"
      | .opening i => toString (Size.bbs i)
      | .raise i => toString (Size.spr i)

instance
  :
    Repr Edge
  where
    reprPrec e _ := repr e.shape

end Edge
end Nlhe
