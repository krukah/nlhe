import Nlhe.Cards.Rank

namespace Nlhe

/-- Tie-breaking cards as a 13-bit rank set, so comparing them as numbers compares kickers high
card first. -/
structure Kickers where
  mask : BitVec 13
  deriving DecidableEq, Repr, Inhabited

namespace Kickers

def empty : Kickers := ⟨0⟩

def ranks (k : Kickers) : List Rank := Rank.all.toList.filter fun r => k.mask.getLsbD r.toFin.val

def ofRanks (ranks : List Rank) : Kickers := ⟨BitVec.ofNat 13 (ranks.foldl (fun m r => m ||| r.bit) 0)⟩

end Kickers
end Nlhe
