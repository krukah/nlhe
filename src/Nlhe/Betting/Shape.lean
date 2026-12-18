import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype
import Nlhe.Betting.Action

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

end Edge.Shape

end Nlhe
