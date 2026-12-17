import Nlhe.Units

namespace Nlhe

/-- A pot-relative bet size as a fraction: `1/2` is half pot, `2/1` a double-pot overbet. -/
structure
  Odds
  where
    numer : Nat
    denom : Nat
  deriving DecidableEq, Repr, Inhabited

namespace Odds

/-- Reduced to lowest terms. -/
def
  reduced
    (n : Nat)
    (d : Nat)
  :
    Odds
  :=
    ⟨n / n.gcd d, d / n.gcd d⟩

/-- The `i`-th size of the raise pool. -/
def
  pool
    (i : Fin 10)
  :
    Odds
  :=
    ⟨(raises[i.val]'i.isLt).1, (raises[i.val]'i.isLt).2⟩

/-- This fraction of a pot, rounded down. Exact: the engine's `f32` product truncates to the
same chip on every size in the pool. -/
def
  chips
    (o   : Odds)
    (pot : Chips)
  :
    Chips
  :=
    pot * o.numer / o.denom

instance
  :
    ToString Odds
  :=
    ⟨fun o => s!"{o.numer}:{o.denom}"⟩

end Odds
end Nlhe
