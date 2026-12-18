import Nlhe.History.Witness

namespace Nlhe

namespace Witness

variable
  {n : Nat}
  (w : Witness n)

/-- The cards say more than the head shows. -/
def
  canKnow
  :
    Bool
  :=
    w.head.street.toNat < w.arr.street.toNat

/-- A draw is due and the cards supply it. -/
def
  canDeal
  :
    Bool
  :=
    w.canKnow && w.head.turn == .chance

/-- Draws inserted while one is due. -/
def
  sprout
  :
    Nat → Witness n → Witness n
  | 0, w => w
  | fuel + 1, w =>
    match w.canDeal, w.head.street.next? with
    | true, some next => sprout fuel { w with actions := w.actions ++ [.draw (Hand.ofList (w.arr.revealed next))] }
    | _, _ => w

/-- Trailing draws removed. -/
def
  recoil
  :
    Nat → Witness n → Witness n
  | 0, w => w
  | fuel + 1, w => if w.canDeal then recoil fuel { w with actions := w.actions.dropLast } else w

def
  canPush
    (a : Action)
  :
    Bool
  :=
    w.head.isAllowed a

def
  canUndo
  :
    Bool
  :=
    !w.actions.isEmpty

/-- The seat to act is ours, and the cards say no more than the head shows. -/
def
  canPlay
  :
    Bool
  :=
    w.head.turn == w.pov && w.head.street == w.arr.street

/-- The cards cover every decision so far. -/
def
  canObserve
  :
    Bool
  :=
    w.head.street == w.arr.street || (w.head.turn == .chance && w.head.street.next? == some w.arr.street)

/-- An action, then any draws it makes due: the engine's `try_push`. -/
def
  push?
    (a : Action)
  :
    Option (Witness n)
  :=
    if w.canPush a then some (sprout 4 { w with actions := w.actions ++ [a] }) else none

/-- The last action and the draws after it taken back. -/
def
  undo
  :
    Witness n
  :=
    recoil 4 { w with actions := w.actions.dropLast }

def
  reset
  :
    Witness n
  :=
    { w with actions := [] }

end Witness
end Nlhe
