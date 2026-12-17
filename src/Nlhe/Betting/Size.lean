import Nlhe.Betting.Odds

namespace Nlhe

/-- An abstract bet size: a slot of the open table or of the raise pool. Indexing the tables
rather than carrying chips makes an off-menu size unrepresentable. -/
inductive
  Size
  where
  | bbs (i : Fin 4)
  | spr (i : Fin 10)
  deriving DecidableEq, Repr, Inhabited

namespace Size

/-- Big blinds of an open slot. -/
def
  blinds
    (i : Fin 4)
  :
    Chips
  :=
    opens[i.val]'i.isLt

def
  chips
    (pot : Chips)
  :
    Size → Chips
  | bbs i => blinds i * bigBlind
  | spr i => (Odds.pool i).chips pot

/-- Pot odds; an open reads as `n:1`. -/
def
  odds
  :
    Size → Odds
  | bbs i => ⟨blinds i, 1⟩
  | spr i => Odds.pool i

instance
  :
    ToString Size
  where
    toString
      | bbs i => s!"{blinds i}bb"
      | spr i => toString (Odds.pool i)

end Size
end Nlhe
