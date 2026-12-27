import Style

/-!
Randomness as a value. A `Seed` names a stream by what it is for, so no generator is threaded through a
solve, trees grow in any order, and a solve run twice gives the same numbers.
-/
namespace Solver

structure
  Seed
  where
    word : UInt64
  deriving Inhabited, DecidableEq, Repr

namespace Seed

/-- SplitMix64's finaliser. -/
def
  scramble
    (z : UInt64)
  :
    UInt64
  :=
    let z := (z ^^^ (z >>> 30)) * 0xBF58476D1CE4E5B9
    let z := (z ^^^ (z >>> 27)) * 0x94D049BB133111EB
    z ^^^ (z >>> 31)

/-- The stream of this one that `salt` names. -/
def
  mix
    (seed : Seed)
    (salt : UInt64)
  :
    Seed
  :=
    ⟨scramble (seed.word + 0x9E3779B97F4A7C15 * (salt + 1))⟩

/-- The stream a natural number names. -/
def
  nth
    (seed : Seed)
    (n    : Nat)
  :
    Seed
  :=
    seed.mix (.ofNat n)

/-- The stream a hashable key names. -/
def
  key
    {α    : Type}
    [Hashable α]
    (seed : Seed)
    (name : α)
  :
    Seed
  :=
    seed.mix (hash name)

/-- A number drawn from `[0, 1)`. -/
def
  uniform
    (seed : Seed)
  :
    Float
  :=
    (scramble seed.word >>> 11).toFloat / 9007199254740992.0

/-- One of `more + 1` things. -/
def
  below
    (seed : Seed)
    (more : Nat)
  :
    Fin (more + 1)
  :=
    .ofNat _ (scramble seed.word).toNat

end Seed
end Solver
