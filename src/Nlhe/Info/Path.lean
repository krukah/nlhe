import Nlhe.Betting.Edge
import Nlhe.Betting.Edge.Equiv
import Nlhe.Betting.Edge.Action
import Nlhe.Betting.Edge.Kind
import Mathlib.Data.List.Basic
import Nlhe.Info.Pack

namespace Nlhe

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
