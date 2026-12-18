import Style
namespace Nlhe

/-- The four betting rounds. -/
inductive
  Street
  where
  | pref
  | flop
  | turn
  | rive
  deriving DecidableEq, Repr, Ord, Inhabited

namespace Street

def
  all
  :
    List Street
  :=
    [pref, flop, turn, rive]

def
  toNat
  :
    Street → Nat
  | pref => 0 | flop => 1 | turn => 2 | rive => 3

/-- The following street; the river has none. -/
def
  next?
  :
    Street → Option Street
  | pref => some flop | flop => some turn | turn => some rive | rive => none

/-- The preceding street; preflop has none. -/
def
  prev?
  :
    Street → Option Street
  | pref => none | flop => some pref | turn => some flop | rive => some turn

/-- Community cards showing. -/
def
  nBoard
  :
    Street → Nat
  | pref => 0 | flop => 3 | turn => 4 | rive => 5

/-- The street a board of `k` cards is on, if any. -/
def
  ofBoard?
  :
    Nat → Option Street
  | 0 => some pref | 3 => some flop | 4 => some turn | 5 => some rive | _ => none

theorem
  ofBoard?_nBoard
    (s : Street)
  :
    ofBoard? s.nBoard = some s
  :=
    by
    cases s <;> rfl

theorem
  nBoard_of_ofBoard?
    {k : Nat}
    {s : Street}
    (h : ofBoard? k = some s)
  :
    s.nBoard = k
  :=
    by
    unfold ofBoard? at h
    split at h <;> cases h <;> rfl

theorem
  nBoard_le
    (s : Street)
  :
    s.nBoard ≤ 5
  :=
    by
    cases s <;> decide

/-- Cards a player sees: hole and board. -/
def
  nObserved
    (s : Street)
  :
    Nat
  :=
    2 + s.nBoard

/-- Cards revealed on arriving at this street. -/
def
  nRevealed
  :
    Street → Nat
  | pref => 2 | flop => 3 | turn => 1 | rive => 1

theorem
  nBoard_next
    {s   : Street}
    {t   : Street}
    (h   : s.next? = some t)
  :
    s.nBoard + t.nRevealed = t.nBoard
  :=
    by
    cases s <;> cases t <;> first | rfl | simp [next?] at h

theorem
  prev?_next
    {s   : Street}
    {t   : Street}
    (h   : s.next? = some t)
  :
    t.prev? = some s
  :=
    by
    cases s <;> cases t <;> first | rfl | simp [next?] at h

theorem
  toNat_next
    {s   : Street}
    {t   : Street}
    (h   : s.next? = some t)
  :
    t.toNat = s.toNat + 1
  :=
    by
    cases s <;> cases t <;> first | rfl | simp [next?] at h

/-- One letter: the engine's `symbol()`. -/
def
  symbol
  :
    Street → String
  | pref => "P" | flop => "F" | turn => "T" | rive => "R"

instance
  :
    ToString Street
  where
    toString
      | pref => "preflop" | flop => "flop" | turn => "turn" | rive => "river"

end Street
end Nlhe
