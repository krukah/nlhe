import Nlhe.Info.Path
import Nlhe.Table.Act
import Nlhe.Table.Translate

namespace Nlhe

/-- The engine's `Stride`: one step of a walk, the state before the action, whose turn it was,
and the edge the action coarsens to. -/
structure
  Stride
    (n : Nat)
  where
    turn : Turn n
    game : Game n
    edge : Edge

/-- The engine's `Recall`: a hand replayed from a root with the blinds posted, by its actions
after them. -/
class
  Recall
    (R : Type)
    (n : outParam Nat)
  where
    root    : R → Game n
    actions : R → List Action

namespace Recall

variable
  {R : Type}
  {n : Nat}
  [Recall R n]
  (x : R)

/-- The actions with the blinds put back. -/
def
  complete
  :
    List Action
  :=
    [.blind smallBlind, .blind bigBlind] ++ actions x

/-- The state the actions lead to. -/
def
  head
  :
    Game n
  :=
    (actions x).foldl Game.act (root x)

/-- Every state the hand passed through, the root first and the head last. -/
def
  states
  :
    List (Game n)
  :=
    (actions x).scanl Game.act (root x)

@[simp]
theorem
  length_states
  :
    (states x).length = (actions x).length + 1
  :=
    by
    simp [states]

theorem
  getLast_states
  :
    (states x).getLast (by simp [states]) = head x
  :=
    by
    simp [states, head, List.getLast_scanl]

/-- Raises in the betting since the last deal. -/
def
  aggression
  :
    Nat
  :=
    (((actions x).reverse.takeWhile Action.isChoice).filter Action.isAggro).length

/-- Each state paired with the action taken there. -/
def
  steps
  :
    List (Game n × Action)
  :=
    (states x).zip (actions x)

/-- The walk's edges from `past`, each action coarsened at the raise depth so far. -/
def
  walkFrom
    (r : Regime)
  :
    Subgame → List (Game n × Action) → List (Stride n)
  | _, [] => []
  | past, (g, a) :: rest =>
    let e := g.edgify r past.aggression a
    ⟨g.turn, g, e⟩ :: walkFrom r (past.flow e) rest

/-- Every step with its canonical edge, consuming no randomness: the engine's `walk`. -/
def
  walk
    (r : Regime)
  :
    List (Stride n)
  :=
    walkFrom r ∅ (steps x)

/-- Each action translated under `t`, the `i`th taking draw `u i`, beside the edge it counts as:
a free raise counts as its canonical edge. -/
def
  translatedFrom
    (r : Regime)
    (t : Translation)
    (u : Nat → ℚ)
  :
    Nat → Subgame → List (Game n × Action) → List (Translated Edge Action × Edge)
  | _, _, [] => []
  | i, past, (g, a) :: rest =>
    let step := g.translate r a past.aggression t (u i)
    let e := match step with
      | .snap e => e
      | .free _ => g.edgify r past.aggression a
    (step, e) :: translatedFrom r t u (i + 1) (past.flow e) rest

/-- The engine's `typed_history`. -/
def
  typedHistory
    (r : Regime)
    (t : Translation)
    (u : Nat → ℚ)
  :
    List (Translated Edge Action)
  :=
    (translatedFrom r t u 0 ∅ (steps x)).map Prod.fst

/-- The edge path: the engine's `history`, which expects a snapping policy and panics on a free
raise; here a free raise counts as its canonical edge. -/
def
  history
    (r : Regime)
    (t : Translation)
    (u : Nat → ℚ)
  :
    List Edge
  :=
    (translatedFrom r t u 0 ∅ (steps x)).map Prod.snd

/-- The betting since the last deal, as a saturated path. -/
def
  subgame
    (r : Regime)
    (t : Translation)
    (u : Nat → ℚ)
  :
    Subgame
  :=
    .ofList ((history x r t u).reverse.takeWhile Edge.isChoice).reverse

/-- The menu at the head. -/
def
  choices
    (r : Regime)
  :
    Path
  :=
    .ofList ((head x).choices r (aggression x))

/-- The cards the draws dealt, in order. -/
def
  dealt
  :
    List Card
  :=
    (actions x).flatMap fun
      | .draw h => h.cards
      | _ => []

end Recall
end Nlhe
