import Nlhe

open Nlhe

def
  hand
    (s : String)
  :
    Hand
  :=
    (Hand.parse? s).getD .empty

#guard (Card.ofIndex 39).rank = .jack ∧ (Card.ofIndex 39).suit = .s
#guard toString (Card.ofIndex 0) = "2c" ∧ toString (Card.ofIndex 51) = "As"
#guard Hand.full.size = 52 ∧ Hand.empty.size = 0
#guard (hand "2c Ts Jc Js").size = 4
#guard toString (hand "Js 2c Jc Ts") = "2cTsJcJs"
#guard (hand "AsKh").complement.size = 50
#guard !(hand "AsKh").overlaps (hand "QdJc") ∧ (hand "AsKh").overlaps (hand "KhJc")
#guard (hand "2c Ts Jc Js").ranks = 0b0001100000001
#guard ((hand "2c 3d 4h 5s 6c 7d 8h 9s Tc Jd Qh Ks Ac").of .c).ranks = 0b1000100010001
#guard ((hand "2c 3d 4h 5s 6c 7d 8h 9s Tc Jd Qh Ks Ac").of .d).ranks = 0b0001000100010
#guard ((hand "2c 3d 4h 5s 6c 7d 8h 9s Tc Jd Qh Ks Ac").of .h).ranks = 0b0010001000100
#guard ((hand "2c 3d 4h 5s 6c 7d 8h 9s Tc Jd Qh Ks Ac").of .s).ranks = 0b0100010001000
#guard (hand "Jc Ts 2c Js").cards.map toString = ["2c", "Ts", "Jc", "Js"]
#guard (hand "Jc Ts 2c Js").minRank = some .two ∧ (hand "Jc Ts 2c Js").maxRank = some .jack
#guard Hand.empty.minRank = none ∧ Hand.empty.maxRank = none
#guard (Card.of .ten .s).index = 35 ∧ Card.ofIndex 35 = Card.of .ten .s
#guard (Hole.parse? "AsAs").isNone ∧ (Hole.parse? "AsKh").isSome ∧ (Hole.parse? "As").isNone
#guard (Hole.parse? "AsKh").map (·.toHand) = (Hole.parse? "KhAs").map (·.toHand)
#guard Street.all.map Street.nObserved = [2, 5, 6, 7]
#guard Deck.full.size = 52 ∧ (Deck.full.lowest 3).map toString = ["2c", "2d", "2h"]
#guard ((Deck.full.deal (mkStdGen 7) 5).1).length = 5 ∧ ((Deck.full.deal (mkStdGen 7) 5).2.1).size = 47
#guard ((Deck.full.hole (mkStdGen 3)).1.map (·.1.toHand.size)) = some 2
#guard Deck.full.toHand = Hand.full ∧ (Deck.ofHand (hand "2c 7d Th As")).size = 4
#guard let (cs, d, _) := Deck.full.deal (mkStdGen 5) 52; cs.eraseDups.length = 52 ∧ d.size = 0

-- `hand_iter.rs`
#guard (HandIterator.of 0 .empty).toList.length = 0
#guard (HandIterator.of 1 .empty).toList.length = 52
#guard (HandIterator.of 2 .empty).toList.length = 1326
#guard (HandIterator.of 0 (Hand.ofBits 0xF)).toList.length = 0
#guard (HandIterator.of 1 (Hand.ofBits 0xF)).toList.length = 48
#guard (HandIterator.of 2 (Hand.ofBits 0xF)).toList.length = 1128
#guard (HandIterator.of 3 .empty).toList.take 10 =
  [0b00111, 0b01011, 0b01101, 0b01110, 0b10011, 0b10101, 0b10110, 0b11001, 0b11010, 0b11100].map Hand.ofBits
#guard (HandIterator.of 3 (Hand.ofBits 0b1111001).complement).toList =
  [
    0b0011001,
    0b0101001,
    0b0110001,
    0b0111000,
    0b1001001,
    0b1010001,
    0b1011000,
    0b1100001,
    0b1101000,
    0b1110000
  ].map Hand.ofBits
#guard HandIterator.combinations 2 (Hand.ofBits 0xF) = 1128
