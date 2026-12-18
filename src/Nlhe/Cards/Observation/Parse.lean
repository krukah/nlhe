import Nlhe.Cards.Observation.Parts

namespace Nlhe

namespace Observation

/-- Reads `"AsKh~Td9c2s"`, pocket then board. -/
def
  parse?
    (s : String)
  :
    Option Observation
  :=
    match s.splitOn "~" with
    | [pocket       ] => do ofHands? (← Hand.parse? pocket) .empty
    | [pocket, board] => do ofHands? (← Hand.parse? pocket) (← Hand.parse? board)
    | _ => none

end Observation
end Nlhe
