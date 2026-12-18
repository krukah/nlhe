import Nlhe.History.Arrangement

namespace Nlhe

namespace Arrangement

/-- Arrangements are a hole and a board, none shared. -/
def
  equivParts
  :
    Arrangement ≃ {x : Hole × Board // x.1.toHand.overlaps x.2.toHand = false}
  where
    toFun a := ⟨(a.pocket, a.board), a.apart⟩
    invFun x := ⟨Observation.equivParts.symm ⟨(x.1.1, x.1.2.toHand), x.1.2.sized_toHand, x.2⟩, x.1.2.order⟩
    left_inv _ := rfl
    right_inv _ := rfl

/-- A hole and a board, none shared. -/
def
  ofParts
    (pocket : Hole)
    (board  : Board)
    (apart  : pocket.toHand.overlaps board.toHand = false)
  :
    Arrangement
  :=
    equivParts.symm ⟨(pocket, board), apart⟩

@[ext]
theorem
  ext
    {a      : Arrangement}
    {b      : Arrangement}
    (pocket : a.pocket = b.pocket)
    (board  : a.board = b.board)
  :
    a = b
  :=
    equivParts.injective (Subtype.ext (Prod.ext pocket board))

instance
  :
    DecidableEq Arrangement
  :=
    fun a b =>
      if same : a.pocket = b.pocket ∧ a.board = b.board then isTrue (ext same.1 same.2)
      else isFalse fun eq => same (eq ▸ ⟨rfl, rfl⟩)

end Arrangement
end Nlhe
