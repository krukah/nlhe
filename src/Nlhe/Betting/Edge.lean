import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.DeriveFintype
import Nlhe.Betting.Action
import Nlhe.Betting.Regime

namespace Nlhe

/-- What an edge stands for: the model of `Edge`. Where `Action` carries exact chips, an edge
names a slot of the bet grid, so the same tree serves every stack depth. There are exactly
nineteen. -/
inductive
  Edge.Shape
  where
  | draw
  | fold
  | check
  | call
  | opening (i : Fin 4)
  | raise (i : Fin 10)
  | shove
  deriving DecidableEq, Repr, Inhabited, Fintype

namespace Edge.Shape

/-- The engine's byte: 1–5 the plain edges, 6–9 the opens, 10–19 the raises. Zero is the empty
slot of a packed path. -/
def
  code
  :
    Shape → Fin 20
  | draw => 1
  | fold => 2
  | check => 3
  | call => 4
  | shove => 5
  | opening i => ⟨6 + i.val, by omega⟩
  | raise i => ⟨10 + i.val, by omega⟩

def
  ofCode?
    (c : Nat)
  :
    Option Shape
  :=
    if c = 1 then some draw
    else if c = 2 then some fold
    else if c = 3 then some check
    else if c = 4 then some call
    else if c = 5 then some shove
    else if h : 6 ≤ c ∧ c < 10 then some (opening ⟨c - 6, by omega⟩)
    else if h : 10 ≤ c ∧ c < 20 then some (raise ⟨c - 10, by omega⟩)
    else none

theorem
  ofCode?_code
    (s : Shape)
  :
    ofCode? s.code.val = some s
  :=
    by
    cases s with
    | opening i =>
      revert i
      decide
    | raise i =>
      revert i
      decide
    | _ => rfl

theorem
  code_ofCode?
  :
    ∀ c : Fin 20, 1 ≤ c.val → (ofCode? c.val).map code = some c
  :=
    by
    decide

theorem
  code_injective
  :
    Function.Injective code
  :=
    fun a b h =>
      Option.some.inj (by rw [← ofCode?_code a, ← ofCode?_code b, h])

theorem
  code_pos
    (s : Shape)
  :
    1 ≤ s.code.val
  :=
    by
    cases s <;> first | decide | (
      simp only [code]
      omega)

end Edge.Shape

/-- An abstract transition, as the engine's byte. -/
structure
  Edge
  where
    private ofByte ::
    private byte  : UInt8
    private valid : 1 ≤ byte.toNat ∧ byte.toNat < 20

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

namespace Shape

def
  isChance
  :
    Shape → Bool
  | draw => true
  | _ => false

def
  isShove
  :
    Shape → Bool
  | shove => true
  | _ => false

def
  isRaise
  :
    Shape → Bool
  | raise _ | opening _ => true
  | _ => false

def
  isFolded
  :
    Shape → Bool
  | fold => true
  | _ => false

end Shape

/-- A deal: byte 1. -/
def
  isChance
    (e : Edge)
  :
    Bool
  :=
    e.byte == 1

def
  isChoice
    (e : Edge)
  :
    Bool
  :=
    !e.isChance

def
  isShove
    (e : Edge)
  :
    Bool
  :=
    e.byte == 5

/-- An open or a raise: bytes 6–19. -/
def
  isRaise
    (e : Edge)
  :
    Bool
  :=
    e.byte ≥ 6

def
  isFolded
    (e : Edge)
  :
    Bool
  :=
    e.byte == 2

def
  isAggro
    (e : Edge)
  :
    Bool
  :=
    e.isRaise || e.isShove

theorem
  exists_ofShape
    (e : Edge)
  :
    ∃ s, e = ofShape s
  :=
    ⟨_, (ofShape_shape e).symm⟩

theorem
  isChance_eq
    (e : Edge)
  :
    e.isChance = e.shape.isChance
  :=
    by
    obtain ⟨s, rfl⟩ := e.exists_ofShape
    rw [shape_ofShape]
    cases s <;> first | rfl | (
      rename_i i
      revert i
      decide)

theorem
  isShove_eq
    (e : Edge)
  :
    e.isShove = e.shape.isShove
  :=
    by
    obtain ⟨s, rfl⟩ := e.exists_ofShape
    rw [shape_ofShape]
    cases s <;> first | rfl | (
      rename_i i
      revert i
      decide)

theorem
  isRaise_eq
    (e : Edge)
  :
    e.isRaise = e.shape.isRaise
  :=
    by
    obtain ⟨s, rfl⟩ := e.exists_ofShape
    rw [shape_ofShape]
    cases s <;> first | rfl | (
      rename_i i
      revert i
      decide)

theorem
  isFolded_eq
    (e : Edge)
  :
    e.isFolded = e.shape.isFolded
  :=
    by
    obtain ⟨s, rfl⟩ := e.exists_ofShape
    rw [shape_ofShape]
    cases s <;> first | rfl | (
      rename_i i
      revert i
      decide)

@[simp]
theorem
  shape_draw
  :
    draw.shape = .draw
  :=
    shape_ofShape _
@[simp]
theorem
  shape_fold
  :
    fold.shape = .fold
  :=
    shape_ofShape _
@[simp]
theorem
  shape_check
  :
    check.shape = .check
  :=
    shape_ofShape _
@[simp]
theorem
  shape_call
  :
    call.shape = .call
  :=
    shape_ofShape _
@[simp]
theorem
  shape_shove
  :
    shove.shape = .shove
  :=
    shape_ofShape _
@[simp]
theorem
  shape_opening
    (i : Fin 4)
  :
    (opening i).shape = .opening i
  :=
    shape_ofShape _
@[simp]
theorem
  shape_raise
    (i : Fin 10)
  :
    (raise i).shape = .raise i
  :=
    shape_ofShape _

def
  ofSize
  :
    Size → Edge
  | .bbs i => opening i
  | .spr i => raise i

/-- The raise and open edges of one `(street, depth)` cell. -/
def
  raises
    (r      : Regime)
    (street : Street)
    (depth  : Nat)
  :
    List Edge
  :=
    (r.sizes street depth).map ofSize

/-- Chips a raise or open edge stands for in a pot of `pot`. -/
def
  chips
    (pot : Chips)
    (e   : Edge)
  :
    Chips
  :=
    match e.shape with
    | .opening i => (Size.bbs i).chips pot
    | .raise i => (Size.spr i).chips pot
    | _ => 0

/-- The edge of an action that maps without context. A raise needs the grid and a blind is in
no tree, so neither has one. -/
def
  ofAction?
  :
    Action → Option Edge
  | .fold => some fold
  | .check => some check
  | .call _ => some call
  | .draw _ => some draw
  | .shove _ => some shove
  | .raise _ | .blind _ => none

/-- The edge of a slot code, if it is one. -/
def
  ofCode?
    (c : Nat)
  :
    Option Edge
  :=
    if h : 1 ≤ c ∧ c < 20 then some ⟨UInt8.ofNat c, by
      simp only [UInt8.toNat_ofNat']
      omega⟩ else none

/-- Decoding inverts encoding: no two edges share a code. -/
theorem
  ofCode?_code
    (e : Edge)
  :
    ofCode? e.code.val = some e
  :=
    by
    have := e.valid
    simp only [
      ofCode?,
      code,
      this,
      and_self,
      ↓reduceDIte,
      Option.some.injEq
    ]
    exact code_injective (Fin.ext (by simp [code]))

theorem
  code_pos
    (e : Edge)
  :
    0 < e.code.val
  :=
    by
      rw [← code_shape]
      exact e.shape.code_pos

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
