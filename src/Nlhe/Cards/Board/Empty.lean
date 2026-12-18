import Nlhe.Cards.Board

namespace Nlhe

namespace Board

def
  empty
  :
    Board
  :=
    ofValid [] List.nodup_nil rfl

@[simp]
theorem
  toList_empty
  :
    empty.toList = []
  :=
    toList_ofValid _ _ _


instance
  :
    Inhabited Board
  :=
    ⟨empty⟩

end Board
end Nlhe
