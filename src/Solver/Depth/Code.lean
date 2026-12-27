import Solver.Depth.Game
import Solver.Depth.Public
import Solver.Profile.Lens

namespace Solver.Depth

variable
  {G : Game}
  {D : Nat}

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
