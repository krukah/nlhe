import Nlhe.Betting.Action
import Nlhe.Betting.Regime

namespace Nlhe

/-- An abstract transition. Where `Action` carries exact chips, an `Edge` names a slot of the
bet grid, so the same tree serves every stack depth. There are exactly nineteen. -/
inductive Edge where
  | draw
  | fold
  | check
  | call
  | opening (i : Fin 4)
  | raise (i : Fin 10)
  | shove
  deriving DecidableEq, Repr, Inhabited

namespace Edge

def isChance : Edge → Bool
  | draw => true
  | _ => false

def isChoice (e : Edge) : Bool := !e.isChance

def isShove : Edge → Bool
  | shove => true
  | _ => false

def isRaise : Edge → Bool
  | raise _ | opening _ => true
  | _ => false

def isFolded : Edge → Bool
  | fold => true
  | _ => false

def isAggro (e : Edge) : Bool := e.isRaise || e.isShove

def ofSize : Size → Edge
  | .bbs i => opening i
  | .spr i => raise i

/-- The raise and open edges of one `(street, depth)` cell. -/
def raises (r : Regime) (street : Street) (depth : Nat) : List Edge := (r.sizes street depth).map ofSize

/-- Chips a raise or open edge stands for in a pot of `pot`. -/
def chips (pot : Chips) : Edge → Chips
  | opening i => (Size.bbs i).chips pot
  | raise i => (Size.spr i).chips pot
  | _ => 0

/-- The edge of an action that maps without context. A raise needs the grid and a blind is in
no tree, so neither has one. -/
def ofAction? : Action → Option Edge
  | .fold => some fold
  | .check => some check
  | .call _ => some call
  | .draw _ => some draw
  | .shove _ => some shove
  | .raise _ | .blind _ => none

/-- The 5-bit code a packed path stores: 1–5 the plain edges, 6–9 the opens, 10–19 the raises.
Zero is the empty slot. -/
def code : Edge → Fin 20
  | draw => 1
  | fold => 2
  | check => 3
  | call => 4
  | shove => 5
  | opening i => ⟨6 + i.val, by omega⟩
  | raise i => ⟨10 + i.val, by omega⟩

def ofCode? (c : Nat) : Option Edge :=
  if c = 1 then some draw
  else if c = 2 then some fold
  else if c = 3 then some check
  else if c = 4 then some call
  else if c = 5 then some shove
  else if h : 6 ≤ c ∧ c < 10 then some (opening ⟨c - 6, by omega⟩)
  else if h : 10 ≤ c ∧ c < 20 then some (raise ⟨c - 10, by omega⟩)
  else none

/-- Decoding inverts encoding: no two edges share a code. -/
theorem ofCode?_code (e : Edge) : ofCode? e.code.val = some e := by
  cases e with
  | opening i => revert i; decide
  | raise i => revert i; decide
  | _ => first | rfl | decide

theorem code_injective {a b : Edge} (h : a.code = b.code) : a = b :=
  Option.some.inj (by rw [← ofCode?_code a, ← ofCode?_code b, h])

theorem code_pos (e : Edge) : 0 < e.code.val := by
  cases e <;> first | decide | (simp only [code]; omega)

instance : ToString Edge where
  toString
    | draw => "?" | fold => "F" | check => "O" | call => "*" | shove => "!"
    | opening i => toString (Size.bbs i)
    | raise i => toString (Size.spr i)

end Edge
end Nlhe
