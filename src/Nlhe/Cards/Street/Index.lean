import Nlhe.Cards.Street

namespace Nlhe

namespace Street

theorem
  toNat_le
    (s : Street)
  :
    s.toNat ≤ 3
  :=
    by
    cases s <;> decide

/-- The street numbered `k`; past three, the river. -/
def
  ofIndex
  :
    Nat → Street
  | 0 => pref | 1 => flop | 2 => turn | _ => rive

theorem
  ofIndex_toNat
    (s : Street)
  :
    ofIndex s.toNat = s
  :=
    by
    cases s <;> rfl

theorem
  toNat_injective
  :
    Function.Injective toNat
  :=
    Function.LeftInverse.injective ofIndex_toNat

/-- Abstraction buckets on this street: the engine's `n_abstractions`, 169 preflop classes, 256
flop and turn clusters, 101 river equities. -/
def
  nAbstractions
  :
    Street → Nat
  | pref => 169 | flop => 256 | turn => 256 | rive => 101

theorem
  nAbstractions_le
    (s : Street)
  :
    s.nAbstractions ≤ 256
  :=
    by
    cases s <;> decide

end Street
end Nlhe
