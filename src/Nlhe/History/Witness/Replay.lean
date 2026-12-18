import Nlhe.History.Witness
import Nlhe.History.Witness.Moves

namespace Nlhe

namespace Witness

variable
  {n : Nat}
  (w : Witness n)

/-- A seat's view of a line: the engine's `try_arrange`. -/
def
  tryArrange
    [NeZero n]
    (pov     : Turn n)
    (reveals : Arrangement)
    (actions : List Action)
    (few     : n ≤ maxSeats := by decide)
  :
    Option (Witness n)
  :=
    actions.foldlM (fun w a => w.push? a) (initial pov reveals few)

/-- The decisions on one street. -/
def
  decisions
    (s : Street)
  :
    List Action
  :=
    (w.actions.foldl (fun (acc : Street × List Action) a =>
      if a.isChance then ((acc.1.next?).getD .rive, acc.2)
      else if acc.1 = s then (acc.1, acc.2 ++ [a]) else acc) (.pref, [])).2

/-- Each decision: who made it, what, and on which street. -/
def
  plays
  :
    List (Fin n × Action × Street)
  :=
    (Recall.steps w).filterMap fun (g, a) =>
      if a.isChoice then g.turn.seat?.map fun seat => (seat, a, g.street) else none

/-- The last seat to bet or raise. -/
def
  aggressor
  :
    Option (Fin n)
  :=
    ((w.plays.filter fun (_, a, _) => a.isAggro).map (·.1)).getLast?

def
  revealed
    (s : Street)
  :
    List Card
  :=
    w.arr.revealed s

/-- The board dealt so far, in order. -/
def
  board
  :
    List Card
  :=
    ([Street.flop, .turn, .rive].filter (·.toNat ≤ w.head.street.toNat)).flatMap w.revealed

/-- The board the draws dealt is the one the cards say. -/
def
  aligned
  :
    Bool
  :=
    w.arr.board.toHand == (w.actions.foldl (fun h a => match a with | .draw d => h.union d | _ => h) .empty)

/-- The actions up to the end of street `s`. -/
def
  truncate
    (s : Street)
  :
    Witness n
  :=
    let kept := ((Recall.states w).tail.zip w.actions).takeWhile (·.1.street.toNat ≤ s.toNat)
    sprout 4 { w with actions := kept.map (·.2) }

/-- New cards, the draws rewritten to deal them. -/
def
  replace
    (reveals : Arrangement)
  :
    Witness n
  :=
    let swap := fun (acc : List Action × List Action) a =>
      if a.isChance then match acc.2 with
        | d :: rest => (acc.1 ++ [d], rest)
        | [] => (acc.1 ++ [a], [])
      else (acc.1 ++ [a], acc.2)
    { w with actions := (w.actions.foldl swap ([], reveals.draws)).1, reveals }

end Witness
end Nlhe
