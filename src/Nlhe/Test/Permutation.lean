import Nlhe

open Nlhe

/-! The engine's `permutation.rs` tests. The inverse laws it tests over all twenty-four are
`Permutation.map_inverse` and `Permutation.comp_inverse`, proved. -/

def
  perm
    (images : Vector Suit 4)
  :
    Permutation
  :=
    (Permutation.ofImages? images).getD 1

def
  cards
    (s : String)
  :
    Hand
  :=
    (Hand.parse? s).getD .empty

#guard [Suit.c, .d, .h, .s].map (perm #v[.h, .s, .c, .d]).map = [.h, .s, .c, .d]
#guard [Suit.c, .d, .h, .s].map (1 : Permutation).map = [.c, .d, .h, .s]
#guard (perm #v[.h, .c, .s, .d]).image (Hand.ofBits 0x44444444) = Hand.ofBits 0x88888888
#guard (Permutation.all.map fun p => p.image (cards "Ac Kd Qh Js")).eraseDups.length = 24
#guard (perm #v[.d, .h, .c, .s]).image (Hand.ofBits 0xAAAA4444) = Hand.ofBits 0xCCCC1111
#guard (perm #v[.s, .c, .d, .h]).image (cards "Ac Kd Qh Js") = cards "As Kc Qd Jh"
#guard (perm #v[.c, .h, .d, .s]).image (cards "2c 3d 4h 5s") = cards "2c 3h 4d 5s"
#guard (1 : Permutation).image (Hand.ofBits 0xDEADBEEFCAFE) = Hand.ofBits 0xDEADBEEFCAFE
#guard (1 : Permutation)⁻¹ = 1
#guard Permutation.all.all fun p => p⁻¹⁻¹ = p
