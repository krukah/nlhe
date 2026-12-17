import Style
namespace Nlhe

/-- Who moves at a node of an `n`-handed game: nobody, the dealer of cards, or a seat that
exists. -/
inductive
  Turn
    (n : Nat)
  where
  | terminal
  | chance
  | choice (seat : Fin n)
  deriving DecidableEq, Repr

namespace Turn

def
  isChoice
    {n : Nat}
  :
    Turn n → Bool
  | choice _ => true
  | _ => false

def
  isChance
    {n : Nat}
  :
    Turn n → Bool
  | chance => true
  | _ => false

def
  isTerminal
    {n : Nat}
  :
    Turn n → Bool
  | terminal => true
  | _ => false

def
  seat?
    {n : Nat}
  :
    Turn n → Option (Fin n)
  | choice seat => some seat
  | _ => none

end Turn
end Nlhe
