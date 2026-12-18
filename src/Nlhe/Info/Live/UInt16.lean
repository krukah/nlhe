import Nlhe.Info.Live

namespace Nlhe

namespace Live

/-- The `u16`: the engine's `u16::from(live)`. -/
def
  toUInt16
    (l : Live)
  :
    UInt16
  :=
    l.mask

/-- The engine's `Live::from(u16)`. -/
def
  ofUInt16
    (mask : UInt16)
  :
    Live
  :=
    ⟨mask⟩

theorem
  ofUInt16_toUInt16
    (l : Live)
  :
    ofUInt16 l.toUInt16 = l
  :=
    rfl

theorem
  toUInt16_ofUInt16
    (mask : UInt16)
  :
    (ofUInt16 mask).toUInt16 = mask
  :=
    rfl

end Live
end Nlhe
