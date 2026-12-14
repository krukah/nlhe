import Nlhe

open Nlhe

def hand (s : String) : Hand := (Hand.parse? s).getD .empty

#guard (Card.ofIndex 39).rank = .jack ∧ (Card.ofIndex 39).suit = .s
#guard toString (Card.ofIndex 0) = "2c" ∧ toString (Card.ofIndex 51) = "As"
#guard Hand.full.size = 52 ∧ Hand.empty.size = 0
#guard (hand "2c Ts Jc Js").size = 4
#guard toString (hand "Js 2c Jc Ts") = "2cTsJcJs"
#guard (hand "AsKh").complement.size = 50
#guard (hand "AsKh").disjoint (hand "QdJc") ∧ !(hand "AsKh").disjoint (hand "KhJc")
#guard (hand "2c Ts Jc Js").ranks = 0b0001100000001
#guard (Hole.parse? "AsAs").isNone ∧ (Hole.parse? "AsKh").isSome ∧ (Hole.parse? "As").isNone
#guard (Hole.parse? "AsKh").map (·.toHand) = (Hole.parse? "KhAs").map (·.toHand)
#guard Street.all.map Street.nObserved = [2, 5, 6, 7]
#guard Deck.full.size = 52 ∧ (Deck.full.lowest 3).map toString = ["2c", "2d", "2h"]
#guard ((Deck.full.deal (mkStdGen 7) 5).1).length = 5 ∧ ((Deck.full.deal (mkStdGen 7) 5).2.1).size = 47
