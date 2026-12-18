import Nlhe.Info.Path.Equiv

namespace Nlhe

namespace Path

variable
  {w : Nat}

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

end Path
end Nlhe
