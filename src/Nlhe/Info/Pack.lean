import Nlhe.Betting.Edge
import Nlhe.Betting.Edge.Action
import Nlhe.Betting.Edge.Kind
import Mathlib.Data.List.Basic

namespace Nlhe

/-! ### Packing edges into words -/

namespace Path

/-- Packs edges five bits apiece, the first in the lowest bits. -/
def
  pack
  :
    List Edge → Nat
  | [] => 0
  | e :: rest => e.code.val + 32 * pack rest

/-- Reads packed edges back, stopping at the first empty slot. -/
def
  unpack
    (word : Nat)
  :
    List Edge
  :=
    if _nonzero : word = 0 then []
    else
      match Edge.ofCode? (word % 32) with
      | some e => e :: unpack (word / 32)
      | none => []
termination_by word
decreasing_by omega

theorem
  unpack_pack
    (edges : List Edge)
  :
    unpack (pack edges) = edges
  :=
    by
    induction edges with
    | nil => simp [pack, unpack]
    | cons e rest ih =>
      have pos := Edge.code_pos e
      have lt := e.code.isLt
      have nonzero : e.code.val + 32 * pack rest ≠ 0 := by omega
      have low : (e.code.val + 32 * pack rest) % 32 = e.code.val := by omega
      have high : (e.code.val + 32 * pack rest) / 32 = pack rest := by omega
      rw [pack, unpack]
      simp only [
        nonzero,
        ↓reduceDIte,
        low,
        Edge.ofCode?_code,
        high,
        ih
      ]

theorem
  pack_lt
    (edges : List Edge)
  :
    pack edges < 32 ^ edges.length
  :=
    by
    induction edges with
    | nil => simp [pack]
    | cons e rest ih =>
      have := e.code.isLt
      rw [pack, List.length_cons, Nat.pow_succ]
      omega

/-- The `i`-th twelve edges. -/
def
  chunk
    (edges : List Edge)
    (i     : Nat)
  :
    List Edge
  :=
    (edges.drop (maxPathEdges * i)).take maxPathEdges

/-- One word of twelve edges. -/
def
  wordOf
    (edges : List Edge)
  :
    UInt64
  :=
    UInt64.ofNat (pack edges)

/-- The engine's `stow`: twelve edges a word, the first word lowest. -/
def
  stow
    (w     : Nat)
    (edges : List Edge)
  :
    Vector UInt64 w
  :=
    ⟨((List.range w).map fun i => wordOf (chunk edges i)).toArray, by simp⟩

theorem
  toNat_wordOf
    {edges : List Edge}
    (short : edges.length ≤ maxPathEdges)
  :
    (wordOf edges).toNat = pack edges
  :=
    by
    have := pack_lt edges
    have : 32 ^ edges.length ≤ 32 ^ 12 := Nat.pow_le_pow_right (by omega) short
    simp only [wordOf, UInt64.toNat_ofNat']
    exact Nat.mod_eq_of_lt (by omega)

theorem
  unpack_wordOf
    (edges : List Edge)
    (i     : Nat)
  :
    unpack (wordOf (chunk edges i)).toNat = chunk edges i
  :=
    by
    have short : (chunk edges i).length ≤ maxPathEdges := List.length_take_le _ _
    rw [toNat_wordOf short, unpack_pack]

/-- Concatenating the chunks gives back every edge that fits. -/
theorem
  flatMap_chunk
  :
    ∀ (w : Nat) (edges : List Edge), edges.length ≤ maxPathEdges * w →
      (List.range w).flatMap (chunk edges) = edges
  | 0, edges, fits => by simp_all [maxPathEdges]
  | w + 1, edges, fits => by
    rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
    have rest := flatMap_chunk w (edges.drop maxPathEdges)
      (by
        simp only [List.length_drop]
        rw [Nat.mul_succ] at fits
        omega)
    have shift : ∀ i, chunk edges (i + 1) = chunk (edges.drop maxPathEdges) i := fun i => by
      simp only [chunk, List.drop_drop, Nat.mul_succ]
      congr 2
      omega
    simp only [shift, rest]
    simp only [chunk, Nat.mul_zero, List.drop_zero, List.take_append_drop]

/-- Reading the stowed words gives back every edge that fits. -/
theorem
  flatMap_stow
    {w     : Nat}
    {edges : List Edge}
    (fits  : edges.length ≤ maxPathEdges * w)
  :
    (stow w edges).toList.flatMap (fun word => unpack word.toNat) = edges
  :=
    by
    simp only [stow, Vector.toList_mk, List.flatMap_map, unpack_wordOf]
    exact flatMap_chunk w edges fits

end Path

end Nlhe
