import Solver.Policy

/-!
Games as the solver sees them. What a node offers depends on what it is: payoffs exist only where the hand is
over, deals only where chance moves, and a mover is always a seat that exists. So nothing here can be asked a
question it has no answer to.
-/
namespace Solver

/-- What happens next at a state of a game for `n`. -/
inductive
  Node
    (n     : Nat)
    (State : Type)
  where
  /-- The hand is over, and pays every seat. What it pays may take a draw to settle. -/
  | over (pays : Seed → Row n)
  /-- Chance picks one of `more + 1` states, all as likely. -/
  | chance (more : Nat) (deal : Fin (more + 1) → State)
  /-- A seat picks an edge. -/
  | seat (who : Fin n)

namespace Node

variable
  {n     : Nat}
  {State : Type}

/-- Whether the same one moves at both. -/
def
  agrees
    {Other : Type}
  :
    Node n State → Node n Other → Bool
  | .over _, .over _ => true
  | .chance more _, .chance other _ => more = other
  | .seat who, .seat other => who = other
  | _, _ => false

def
  isOver
  :
    Node n State → Bool
  | .over _ => true
  | _ => false

def
  isChance
  :
    Node n State → Bool
  | .chance .. => true
  | _ => false

/-- Chance picks one of `deals`, or the node is `other` if there are none. -/
def
  ofDeals
    (deals : Array State)
    (other : Node n State)
  :
    Node n State
  :=
    match size : deals.size with
    | 0 => other
    | more + 1 => .chance more fun i ↦ deals[i]

def
  who?
  :
    Node n State → Option (Fin n)
  | .seat who => some who
  | _ => none

end Node

/-- A game for `rivals + 1` seats. A state carries whatever of its history the game's encodings read. -/
structure
  Game
  where
    rivals   : Nat
    State    : Type
    Edge     : Type
    [edgeEq : DecidableEq Edge]
    node     : State → Node (rivals + 1) State
    /-- The state an edge leads to from a seat's node. -/
    apply    : State → Edge → State
    /-- Whether two edges lead to one state. -/
    same     : State → Edge → Edge → Bool := fun _ a b ↦ a = b
    /-- States past which a solve should not look, though the game goes on. -/
    frontier : State → Bool := fun _ ↦ false

namespace Game

attribute [instance] edgeEq

/-- Everyone at the table. -/
abbrev
  seats
    (G : Game)
  :
    Nat
  :=
    G.rivals + 1

abbrev
  Seat
    (G : Game)
  :
    Type
  :=
    Fin G.seats

/-- What a hand is worth to every seat. -/
abbrev
  Pays
    (G : Game)
  :
    Type
  :=
    Row G.seats

end Game

/-- The edges open at a decision. There is always one. -/
structure
  Menu
    (Edge : Type)
  where
    edges : Array Edge
    some  : 0 < edges.size

namespace Menu

variable
  {Edge : Type}

abbrev
  count
    (menu : Menu Edge)
  :
    Nat
  :=
    menu.edges.size

abbrev
  edge
    (menu : Menu Edge)
    (i    : Fin menu.count)
  :
    Edge
  :=
    menu.edges[i]

/-- Where an edge is on the menu, if it is there. -/
def
  find?
    [DecidableEq Edge]
    (menu : Menu Edge)
    (edge : Edge)
  :
    Option (Fin menu.count)
  :=
    menu.edges.finIdxOf? edge

/-- `edges`, or `other` alone if there are none. -/
def
  ofArray
    (edges : Array Edge)
    (other : Edge)
  :
    Menu Edge
  :=
    if some : 0 < edges.size then
      ⟨edges, some⟩
    else
      ⟨#[other], by simp⟩

/-- The same menu, its edges written another way. -/
def
  map
    {Other : Type}
    (menu  : Menu Edge)
    (write : Edge → Other)
  :
    Menu Other
  :=
    ⟨menu.edges.map write, by simpa using menu.some⟩

end Menu

/-- What a solve tells states apart by: what everyone sees, and what one seat sees. The menu is a function of
the public half, so states that look alike offer the same edges. -/
structure
  Encoding
    (G : Game)
  where
    Public   : Type
    Secret   : Type
    [publicEq : DecidableEq Public]
    [publicHash : Hashable Public]
    [secretEq : DecidableEq Secret]
    [secretHash : Hashable Secret]
    menu     : Public → Menu G.Edge
    publicOf : G.State → Public
    secretOf : G.State → G.Seat → Secret
    /-- The regret an edge starts with. -/
    prior    : G.Edge → Float := fun _ ↦ 0

namespace Encoding

variable
  {G    : Game}
  (code : Encoding G)

attribute [instance] publicEq publicHash secretEq secretHash

/-- An information set: all that a seat knows when it acts. -/
abbrev
  Info
  :
    Type
  :=
    code.Public × code.Secret

abbrev
  count
    (info : code.Info)
  :
    Nat
  :=
    (code.menu info.1).count

abbrev
  edge
    (info : code.Info)
    (i    : Fin (code.count info))
  :
    G.Edge
  :=
    (code.menu info.1).edge i

def
  infoOf
    (state : G.State)
    (seat  : G.Seat)
  :
    code.Info
  :=
    (code.publicOf state, code.secretOf state seat)

end Encoding
end Solver
