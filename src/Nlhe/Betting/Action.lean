import Nlhe.Units
import Nlhe.Cards.Hand
import Nlhe.Cards.Hand.Cards

namespace Nlhe

/-- An exact transition: a betting decision with its chips, a deal with its cards, or a blind
post. -/
inductive
  Action
  where
  | check
  | fold
  | draw  (cards : Hand)
  | call  (chips : Chips)
  | raise (chips : Chips)
  | shove (chips : Chips)
  | blind (chips : Chips)
  deriving DecidableEq, Repr, Inhabited

namespace Action

def
  isChance
  :
    Action → Bool
  | draw _ => true
  | _ => false

def
  isChoice
    (a : Action)
  :
    Bool
  :=
    !a.isChance

def
  isAggro
  :
    Action → Bool
  | raise _ | shove _ => true
  | _ => false

def
  isPassive
  :
    Action → Bool
  | fold | check => true
  | _ => false

/-- Chips the action commits. -/
def
  chips
  :
    Action → Chips
  | call c | raise c | shove c | blind c => c
  | _ => 0

def
  symbol
  :
    Action → String
  | fold => "F" | check => "X" | draw h => toString h
  | call n => s!"C{n}" | blind n => s!"B{n}" | raise n => s!"R{n}" | shove n => s!"S{n}"

instance
  :
    ToString Action
  :=
    ⟨symbol⟩

end Action
end Nlhe
