import Nlhe.History.Arrangement

namespace Nlhe

namespace Arrangement

/-- The cards, hole low to high, then the board as dealt: the engine's `vec`. -/
def
  vec
    (a : Arrangement)
  :
    List Card
  :=
    a.pocket.toHand.cards ++ a.board.toList

def
  len
    (a : Arrangement)
  :
    Nat
  :=
    a.vec.length

def
  get?
    (a : Arrangement)
    (i : Nat)
  :
    Option Card
  :=
    a.vec[i]?

def
  contains
    (a : Arrangement)
    (c : Card)
  :
    Bool
  :=
    a.pocket.toHand.contains c || a.board.toHand.contains c


instance
  :
    ToString Arrangement
  :=
    ⟨fun a => " ".intercalate (a.vec.map toString)⟩

instance
  :
    Repr Arrangement
  :=
    ⟨fun a _ => toString a⟩

end Arrangement
end Nlhe
