import Nlhe.Betting.Edge

namespace Nlhe

/-- A sequence of edges, oldest first, as an info-set key holds it. -/
abbrev Path := List Edge

namespace Path

/-- Aggressive edges since the last deal: the depth that picks the raise grid. -/
def aggression (p : Path) : Nat := ((p.reverse.takeWhile Edge.isChoice).filter Edge.isAggro).length

/-- The street reached, by counting deals. -/
def street (p : Path) : Street :=
  match (p.filter Edge.isChance).length with
  | 0 => .pref | 1 => .flop | 2 => .turn | _ => .rive

/-- Street-scoped accumulation: a deal starts the path over. -/
def flow (p : Path) (e : Edge) : Path := if e.isChance then [] else p ++ [e]

/-- Packs edges five bits apiece, the first in the lowest bits. Twelve fill a `UInt64` word. -/
def pack : Path → Nat
  | [] => 0
  | e :: rest => e.code.val + 32 * pack rest

def unpack (word : Nat) : Path :=
  if _nonzero : word = 0 then []
  else
    match Edge.ofCode? (word % 32) with
    | some e => e :: unpack (word / 32)
    | none => []
termination_by word
decreasing_by omega

/-- The packed key is lossless: no two paths share one. -/
theorem unpack_pack (p : Path) : unpack (pack p) = p := by
  induction p with
  | nil => simp [pack, unpack]
  | cons e rest ih =>
    have pos := Edge.code_pos e
    have lt := e.code.isLt
    have nonzero : e.code.val + 32 * pack rest ≠ 0 := by omega
    have low : (e.code.val + 32 * pack rest) % 32 = e.code.val := by omega
    have high : (e.code.val + 32 * pack rest) / 32 = pack rest := by omega
    rw [pack, unpack]
    simp only [nonzero, ↓reduceDIte, low, Edge.ofCode?_code, high, ih]

theorem pack_injective {p q : Path} (h : pack p = pack q) : p = q := by
  rw [← unpack_pack p, ← unpack_pack q, h]

/-- The `i`-th 64-bit word of the packed key. -/
def word (p : Path) (i : Nat) : UInt64 := UInt64.ofNat (pack ((p.drop (i * maxPathEdges)).take maxPathEdges))

end Path
end Nlhe
