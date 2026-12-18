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

/-- The engine's `Path<W>`: edges packed five bits apiece into `w` words, twelve to a word, the
first edge in the lowest bits of the first word. The model is a list of at most `12 * w` edges,
oldest first. -/
structure
  Path
    (w : Nat := 1)
  where
    private ofStowed ::
    private words' : Vector UInt64 w
    private valid  : ∃ edges : List Edge, edges.length ≤ maxPathEdges * w ∧ words' = Path.stow w edges

/-- The engine's `Subgame`: the current street's edges, one word heads-up. -/
abbrev
  Subgame
  :=
    Path 1

namespace Path

variable
  {w : Nat}

/-- The engine's `CAPACITY`. -/
def
  capacity
    (w : Nat)
  :
    Nat
  :=
    maxPathEdges * w

/-- The packed words, least significant first: the engine's `words()`. -/
def
  words
    (p : Path w)
  :
    Vector UInt64 w
  :=
    p.words'

/-- The edges, oldest first. -/
def
  toList
    (p : Path w)
  :
    List Edge
  :=
    p.words.toList.flatMap fun word => unpack word.toNat

/-- The engine's `saturated`: the newest `capacity w` edges. -/
def
  ofList
    (edges : List Edge)
  :
    Path w
  :=
    let kept := edges.drop (edges.length - capacity w)
    ⟨stow w kept, kept, by
      simp only [kept, List.length_drop, capacity]
      omega, rfl⟩

/-- The engine's `Path::from([u64; W])`, reading the words as packed edges. Words not in the
packed layout keep the edges they decode to. -/
def
  ofWords
    (words : Vector UInt64 w)
  :
    Path w
  :=
    ofList (words.toList.flatMap fun word => unpack word.toNat)

theorem
  toList_ofList
    (edges : List Edge)
  :
    (ofList edges : Path w).toList = edges.drop (edges.length - capacity w)
  :=
    by
    simp only [toList, words, ofList]
    exact flatMap_stow (by
      simp only [List.length_drop, capacity]
      omega)

theorem
  toList_ofList_of_le
    {edges : List Edge}
    (fits  : edges.length ≤ capacity w)
  :
    (ofList edges : Path w).toList = edges
  :=
    by
    rw [toList_ofList, Nat.sub_eq_zero_of_le fits, List.drop_zero]

theorem
  length_toList_le
    (p : Path w)
  :
    p.toList.length ≤ capacity w
  :=
    by
    obtain ⟨_, ⟨edges, fits, eq⟩⟩ := p
    simp only [toList, words, eq, flatMap_stow fits]
    exact fits

theorem
  ofList_toList
    (p : Path w)
  :
    ofList p.toList = p
  :=
    by
    obtain ⟨words, ⟨edges, fits, eq⟩⟩ := p
    have list : (⟨words, edges, fits, eq⟩ : Path w).toList = edges := by
      simp only [toList, Path.words, eq, flatMap_stow fits]
    subst eq
    simp only [
      ofList,
      list,
      capacity,
      Nat.sub_eq_zero_of_le fits,
      List.drop_zero
    ]

theorem
  ofWords_words
    (p : Path w)
  :
    ofWords p.words = p
  :=
    ofList_toList p

theorem
  toList_injective
  :
    Function.Injective (toList : Path w → List Edge)
  :=
    fun a b h => by
      rw [← ofList_toList a, ← ofList_toList b, h]

@[ext]
theorem
  ext
    {a   : Path w}
    {b   : Path w}
    (h   : a.toList = b.toList)
  :
    a = b
  :=
    toList_injective h

/-- Paths are lists of edges that fit. -/
def
  equivList
  :
    Path w ≃ {edges : List Edge // edges.length ≤ capacity w}
  where
    toFun p := ⟨p.toList, p.length_toList_le⟩
    invFun l := ofList l.val
    left_inv := ofList_toList
    right_inv l := Subtype.ext (toList_ofList_of_le l.property)

instance
  :
    DecidableEq (Path w)
  :=
    fun a b =>
      decidable_of_iff (a.words = b.words) ⟨fun h => by
        obtain ⟨_, ⟨ea, fa, qa⟩⟩ := a
        obtain ⟨_, ⟨eb, fb, qb⟩⟩ := b
        simp only [words] at h
        subst h
        rfl, fun h => h ▸ rfl⟩

instance
  :
    EmptyCollection (Path w)
  :=
    ⟨ofList []⟩

instance
  :
    Inhabited (Path w)
  :=
    ⟨∅⟩

@[simp]
theorem
  toList_empty
  :
    (∅ : Path w).toList = []
  :=
    toList_ofList_of_le (Nat.zero_le _)

/-- Number of edges: the engine's `length()`. -/
def
  length
    (p : Path w)
  :
    Nat
  :=
    p.toList.length

/-- Appends an edge, pushing the oldest out once full. -/
def
  push
    (p : Path w)
    (e : Edge)
  :
    Path w
  :=
    ofList (p.toList ++ [e])

/-- Newest first: the engine's `rev()` collected back into a path. -/
def
  reverse
    (p : Path w)
  :
    Path w
  :=
    ofList p.toList.reverse

theorem
  toList_push_of_lt
    {p    : Path w}
    (room : p.length < capacity w)
    (e    : Edge)
  :
    (p.push e).toList = p.toList ++ [e]
  :=
    toList_ofList_of_le (by
      simp only [List.length_append, List.length_singleton]
      exact room)

@[simp]
theorem
  toList_reverse
    (p : Path w)
  :
    p.reverse.toList = p.toList.reverse
  :=
    toList_ofList_of_le (by
      rw [List.length_reverse]
      exact p.length_toList_le)

/-- Aggressive edges since the last deal: the depth that picks the raise grid. -/
def
  aggression
    (p : Path w)
  :
    Nat
  :=
    ((p.toList.reverse.takeWhile Edge.isChoice).filter Edge.isAggro).length

/-- The street reached, by counting deals. -/
def
  street
    (p : Path w)
  :
    Street
  :=
    match (p.toList.filter Edge.isChance).length with
    | 0 => .pref | 1 => .flop | 2 => .turn | _ => .rive

/-- Street-scoped accumulation: a deal starts the path over. -/
def
  flow
    (p : Path w)
    (e : Edge)
  :
    Path w
  :=
    if e.isChance then ∅ else p.push e

/-- Iterates the edges oldest first. -/
instance
  {m : Type → Type}
  [Monad m]
  :
    ForIn m (Path w) Edge
  :=
    ⟨fun p init f => ForIn.forIn p.toList init f⟩

instance
  :
    Membership Edge (Path w)
  :=
    ⟨fun p e => e ∈ p.toList⟩

instance
  :
    ToString (Path w)
  :=
    ⟨fun p => "/".intercalate (p.toList.map toString)⟩

instance
  :
    Repr (Path w)
  :=
    ⟨fun p _ => repr p.toList⟩

end Path
end Nlhe
