import Solver.Leduc.Game
import Solver.Leduc.Public
import Solver.Profile.Lens

namespace Solver.Leduc

open Pack

/-- Everyone sees the betting and the board's rank. A seat knows its own rank through `blur`. -/
private abbrev
  blurred
    (blur : Rank → Rank)
  :
    Encoding game
  :=
    {
      Public
      Secret := Rank
      menu := fun seen ↦ (seen.second.getD seen.first).menu
      publicOf := fun state ↦
        match state with
        | .deal => ⟨none, .start, none⟩
        | .first _ spot => ⟨none, spot, none⟩
        | .foldFirst _ spot => ⟨none, spot, none⟩
        | .turn _ early => ⟨none, early, some .start⟩
        | .second _ board early spot => ⟨some (rank board), early, some spot⟩
        | .foldSecond _ board early spot => ⟨some (rank board), early, some spot⟩
        | .show _ board early late => ⟨some (rank board), early, some late⟩
      secretOf := fun state seat ↦ blur (rank state.hole[seat])
    }

/-- Every rank told apart. -/
abbrev
  code
  :
    Encoding game
  :=
    blurred id

/-- A queen taken for a king. -/
private def
  dull
    (rank : Rank)
  :
    Rank
  :=
    if rank = 1 then 2 else rank

abbrev
  coarse
  :
    Encoding game
  :=
    blurred dull

/-- A policy that takes a queen for a king, asked about each. -/
def
  blur
  :
    Lens code coarse
  :=
    {
      info := fun (seen, rank) ↦ (seen, dull rank)
      edge := fun _ i ↦ some i
    }

end Solver.Leduc
