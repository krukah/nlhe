import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Relabel
import Nlhe.Cards.Hand.Suit
import Nlhe.Cards.Hand.Size
import Nlhe.Cards.Hand.Finset
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.Algebra.Group.Equiv.Defs

namespace Nlhe

/-- A relabeling of the four suits. There are twenty-four, and a value is its position among
them, so it is one small number at runtime and cannot fail to be a bijection. The engine holds the
four images, `[Suit; 4]`; here they are `map`, read from a table. Its model is
`equivPerm : Permutation ≃* Equiv.Perm Suit`. -/
structure
  Permutation
  where
    index : Fin 24
  deriving DecidableEq, Repr, Inhabited

namespace Permutation

/-- Every relabeling, as the images of clubs, diamonds, hearts, spades, in lexicographic order. -/
def
  table
  :
    Vector (Vector Suit 4) 24
  :=
    #v[
      #v[.c, .d, .h, .s], #v[.c, .d, .s, .h], #v[.c, .h, .d, .s], #v[.c, .h, .s, .d],
      #v[.c, .s, .d, .h], #v[.c, .s, .h, .d], #v[.d, .c, .h, .s], #v[.d, .c, .s, .h],
      #v[.d, .h, .c, .s], #v[.d, .h, .s, .c], #v[.d, .s, .c, .h], #v[.d, .s, .h, .c],
      #v[.h, .c, .d, .s], #v[.h, .c, .s, .d], #v[.h, .d, .c, .s], #v[.h, .d, .s, .c],
      #v[.h, .s, .c, .d], #v[.h, .s, .d, .c], #v[.s, .c, .d, .h], #v[.s, .c, .h, .d],
      #v[.s, .d, .c, .h], #v[.s, .d, .h, .c], #v[.s, .h, .c, .d], #v[.s, .h, .d, .c]]

/-- Where a suit is sent. -/
def
  map
    (p    : Permutation)
    (suit : Suit)
  :
    Suit
  :=
    (table[p.index.val]'p.index.isLt)[suit.toFin.val]'suit.toFin.isLt

/-- All twenty-four. -/
def
  all
  :
    List Permutation
  :=
    (List.range 24).filterMap fun i => if lt : i < 24 then some ⟨⟨i, lt⟩⟩ else none

/-- The relabeling with the given images, if they are four distinct suits. -/
def
  ofImages?
    (images : Vector Suit 4)
  :
    Option Permutation
  :=
    all.find? fun p => table[p.index.val]'p.index.isLt == images

def
  identity
  :
    Permutation
  :=
    ⟨0⟩

private theorem
  isSome_comp
    (p : Permutation)
    (q : Permutation)
  :
    (ofImages? (Vector.ofFn fun i => q.map (p.map (Suit.ofFin i)))).isSome
  :=
    by
    cases p with
    | mk i => cases q with
      | mk j =>
        revert i j
        decide

/-- First one, then the other. -/
def
  comp
    (p : Permutation)
    (q : Permutation)
  :
    Permutation
  :=
    (ofImages? (Vector.ofFn fun i => q.map (p.map (Suit.ofFin i)))).get (isSome_comp p q)

private theorem
  isSome_inverse
    (p : Permutation)
  :
    (all.find? fun q => p.comp q == identity).isSome
  :=
    by
    cases p with
    | mk i =>
      revert i
      decide

/-- The relabeling that undoes this one. -/
def
  inverse
    (p : Permutation)
  :
    Permutation
  :=
    (all.find? fun q => p.comp q == identity).get (isSome_inverse p)

end Permutation
end Nlhe
