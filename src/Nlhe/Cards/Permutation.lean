import Nlhe.Cards.Suit

namespace Nlhe

/-- A relabeling of the four suits. There are twenty-four, and a value is its position among
them, so it is one small number at runtime and cannot fail to be a bijection. -/
structure Permutation where
  index : Fin 24
  deriving DecidableEq, Repr, Inhabited

namespace Permutation

/-- Every relabeling, as the images of clubs, diamonds, hearts, spades, in lexicographic order. -/
def table : Vector (Vector Suit 4) 24 :=
  #v[
    #v[.c, .d, .h, .s], #v[.c, .d, .s, .h], #v[.c, .h, .d, .s], #v[.c, .h, .s, .d],
    #v[.c, .s, .d, .h], #v[.c, .s, .h, .d], #v[.d, .c, .h, .s], #v[.d, .c, .s, .h],
    #v[.d, .h, .c, .s], #v[.d, .h, .s, .c], #v[.d, .s, .c, .h], #v[.d, .s, .h, .c],
    #v[.h, .c, .d, .s], #v[.h, .c, .s, .d], #v[.h, .d, .c, .s], #v[.h, .d, .s, .c],
    #v[.h, .s, .c, .d], #v[.h, .s, .d, .c], #v[.s, .c, .d, .h], #v[.s, .c, .h, .d],
    #v[.s, .d, .c, .h], #v[.s, .d, .h, .c], #v[.s, .h, .c, .d], #v[.s, .h, .d, .c]]

/-- Where a suit is sent. -/
def map (p : Permutation) (suit : Suit) : Suit := (table[p.index.val]'p.index.isLt)[suit.toFin.val]'suit.toFin.isLt

/-- All twenty-four. -/
def all : List Permutation := (List.range 24).filterMap fun i => if lt : i < 24 then some ⟨⟨i, lt⟩⟩ else none

/-- The relabeling with the given images, if they are four distinct suits. -/
def ofImages? (images : Vector Suit 4) : Option Permutation :=
  all.find? fun p => table[p.index.val]'p.index.isLt == images

def identity : Permutation := ⟨0⟩

/-- First one, then the other. -/
def comp (p q : Permutation) : Permutation :=
  (ofImages? (Vector.ofFn fun i => q.map (p.map (Suit.ofFin i)))).getD identity

def inverse (p : Permutation) : Permutation := (all.find? fun q => p.comp q == identity).getD identity

instance : Mul Permutation := ⟨fun p q => q.comp p⟩

instance : One Permutation := ⟨identity⟩

@[simp] theorem map_identity (suit : Suit) : identity.map suit = suit := by cases suit <;> rfl

/-- A relabeling never merges two suits. -/
theorem map_injective (p : Permutation) {a b : Suit} (same : p.map a = p.map b) : a = b := by
  cases p with
  | mk i => revert same; cases a <;> cases b <;> revert i <;> decide

@[simp] theorem map_comp (p q : Permutation) (suit : Suit) : (p.comp q).map suit = q.map (p.map suit) := by
  cases p with
  | mk i =>
    cases q with
    | mk j => cases suit <;> revert i j <;> decide

@[simp] theorem map_inverse (p : Permutation) (suit : Suit) : p.inverse.map (p.map suit) = suit := by
  cases p with
  | mk i => cases suit <;> revert i <;> decide

@[simp] theorem map_map_inverse (p : Permutation) (suit : Suit) : p.map (p.inverse.map suit) = suit := by
  cases p with
  | mk i => cases suit <;> revert i <;> decide

/-- A relabeling is its images: the twenty-four are distinct. -/
theorem ext {p q : Permutation} (same : ∀ suit, p.map suit = q.map suit) : p = q := by
  have c := same .c
  have d := same .d
  have h := same .h
  cases p with
  | mk i =>
    cases q with
    | mk j =>
      clear same
      revert c d h
      revert i j
      decide

theorem comp_inverse (p : Permutation) : p.comp p.inverse = identity := ext fun suit => by simp

theorem inverse_comp (p : Permutation) : p.inverse.comp p = identity := ext fun suit => by simp

theorem comp_assoc (p q r : Permutation) : (p.comp q).comp r = p.comp (q.comp r) := ext fun suit => by simp

end Permutation
end Nlhe
