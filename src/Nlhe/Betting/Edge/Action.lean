import Nlhe.Betting.Edge
import Nlhe.Betting.Edge.Equiv

namespace Nlhe

namespace Edge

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

end Edge
end Nlhe
