import Nlhe.Cards.Observation

namespace Nlhe

namespace Observation

/-- A hole and a board of a street's size, apart. -/
def
  ofHole?
    (pocket : Hole)
    (board  : Hand)
  :
    Option Observation
  :=
    if valid : (Street.ofBoard? board.size).isSome ∧ pocket.toHand.overlaps board = false then
      some ⟨pocket, board, valid.1, valid.2⟩
    else none

theorem
  sized
    (o : Observation)
  :
    (Street.ofBoard? o.board.size).isSome
  :=
    o.sizes

theorem
  overlaps_pocket_board
    (o : Observation)
  :
    o.pocket.toHand.overlaps o.board = false
  :=
    o.apart

@[simp]
theorem
  ofHole?_pocket_board
    (o : Observation)
  :
    ofHole? o.pocket o.board = some o
  :=
    by
    simp [
      ofHole?,
      o.sizes,
      o.apart,
      Observation.pocket,
      Observation.board
    ]

theorem
  ofHole?_some
    {pocket : Hole}
    {board  : Hand}
    {o      : Observation}
    (eq     : ofHole? pocket board = some o)
  :
    o.pocket = pocket ∧ o.board = board
  :=
    by
    unfold ofHole? at eq
    split at eq
    · cases eq
      exact ⟨rfl, rfl⟩
    · cases eq

end Observation
end Nlhe
