import Solver.Source

/-!
Depth-limited solving, after Brown, Sandholm and Amos (2018). Where a solve should look no further, every seat
picks one of `D` ways to play on, unseen by the others, and the hand is priced. The result is a game like any
other: it pays every seat, whoever the solve is walking for.
-/
namespace Solver.Depth

/-- An edge of the game, or a way to play on past its horizon. -/
inductive
  Edge
    (Inner : Type)
    (D     : Nat)
  where
  | game (edge : Inner)
  | pick (way : Fin D)
  deriving DecidableEq

/-- Where a hand is: in play, or at the horizon with the picks of the seats before `next`, or with them all. -/
inductive
  Phase
    (seats : Nat)
    (D     : Nat)
  where
  | play
  | pick (next : Fin seats) (made : Vector (Fin D) next)
  | priced (picks : Vector (Fin D) seats)

structure
  State
    (G : Game)
    (D : Nat)
  where
    inner : G.State
    /-- The deals still to look past. -/
    left  : Nat
    phase : Phase G.seats D

variable
  {G : Game}
  {D : Nat}

/-- Whether a solve with so many deals left should look no further. -/
def
  halts
    (inner : G.State)
    (left  : Nat)
  :
    Bool
  :=
    match G.node inner with
    | .over _ => false
    | .chance .. => left = 0 || G.frontier inner
    | .seat _ => G.frontier inner

/-- A state come to in play. -/
def
  enter
    (inner : G.State)
    (left  : Nat)
  :
    State G D
  :=
    {
      inner
      left
      phase := if halts inner left then .pick 0 #v[] else .play
    }

/-- One more pick, and the price is due once everyone has made one. -/
def
  Phase.push
    {seats : Nat}
    (next  : Fin seats)
    (made  : Vector (Fin D) next)
    (way   : Fin D)
  :
    Phase seats D
  :=
    if more : next + 1 < seats then
      .pick ⟨next + 1, more⟩ (made.push way)
    else
      .priced ((made.push way).cast (by omega))

/-- The game as far as the horizon. -/
@[reducible]
def
  game
    (source : Source G D)
  :
    Game
  :=
    {
      rivals := G.rivals
      State := State G D
      Edge := Edge G.Edge D
      node := fun state ↦
        match state.phase with
        | .pick next _ => .seat next
        | .priced picks => .over (source.price { real := state.inner } picks)
        | .play =>
          match G.node state.inner with
          | .over pays => .over pays
          | .chance more deal => .chance more fun i ↦ enter (deal i) (state.left - 1)
          | .seat who => .seat who
      apply := fun state edge ↦
        match state.phase, edge with
        | .play, .game edge => enter (G.apply state.inner edge) state.left
        | .pick next made, .pick way => { state with phase := .push next made way }
        | _, _ => state
      same := fun state a b ↦
        match a, b with
        | .game a, .game b => G.same state.inner a b
        | a, b => a = b
    }

/-- What everyone sees: the game, or that it is a seat's turn to pick. Nobody sees the picks. -/
inductive
  Public
    (Inner : Type)
    (seats : Nat)
  where
  | game (seen : Inner)
  | pick (seen : Inner) (who : Fin seats)
  deriving DecidableEq, Hashable

def
  Public.inner
    {Inner : Type}
    {seats : Nat}
  :
    Public Inner seats → Inner
  | .game seen => seen
  | .pick seen _ => seen

@[reducible]
def
  code
    [NeZero D]
    (source : Source G D)
  :
    Encoding (game source)
  :=
    {
      Public := Public source.code.Public G.seats
      Secret := source.code.Secret
      menu := fun
        | .game seen => (source.code.menu seen).map .game
        | .pick _ _ => ⟨Array.ofFn .pick, by simpa using Nat.pos_of_neZero D⟩
      publicOf := fun state ↦
        let seen := source.code.publicOf state.inner
        match state.phase with
        | .pick next _ => .pick seen next
        | _ => .game seen
      secretOf := fun state seat ↦ source.code.secretOf state.inner seat
      prior := fun
        | .game edge => source.code.prior edge
        | .pick _ => 0
    }

/-- The blueprint knows the game, and has nothing to say of the picks. -/
def
  lens
    [NeZero D]
    (source : Source G D)
  :
    Lens (code source) source.code
  :=
    {
      info := fun (seen, secret) ↦ (seen.inner, secret)
      edge := fun
        | (.game _, _), i => some (i.cast (by simp [Encoding.count, Menu.count, Menu.map, Public.inner]))
        | (.pick _ _, _), _ => none
    }

end Solver.Depth
