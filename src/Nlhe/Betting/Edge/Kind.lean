import Nlhe.Betting.Edge

namespace Nlhe

namespace Edge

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

end Edge
end Nlhe
