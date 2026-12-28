import Nlhe.Translate.Lattice.Bracket

namespace Nlhe

namespace Lattice

variable
  {P : Type}
  (l : Lattice P)

/-- The pseudo-harmonic chance of the lower anchor [Ganzfried & Sandholm 2013]:
`(B - x)(1 + A) / ((B - A)(1 + x))` for `x` between anchors `A` and `B`. -/
def
  pharmonic
    (b : l.Bracket)
    (x : ℚ)
  :
    ℚ
  :=
    let low := l.scalar b.low
    let high := l.scalar b.high
    (high - x) * (1 + low) / ((high - low) * (1 + x))

/-- Between two nonnegative anchors the lower one's pseudo-harmonic chance is a probability. -/
theorem
  pharmonic_mem_Icc
    {b        : l.Bracket}
    {x        : ℚ}
    (nonneg   : 0 ≤ l.scalar b.low)
    (above    : l.scalar b.low ≤ x)
    (below    : x ≤ l.scalar b.high)
    (distinct : l.scalar b.low < l.scalar b.high)
  :
    l.pharmonic b x ∈ Set.Icc 0 1
  :=
    by
    simp only [pharmonic]
    have den : 0 < (l.scalar b.high - l.scalar b.low) * (1 + x) := by nlinarith
    refine ⟨div_nonneg (by nlinarith) den.le, (div_le_one₀ den).mpr (by nlinarith)⟩

/-- The engine's `harmonic`, given the uniform draw `u ∈ [0, 1)` its generator would make. -/
def
  harmonic
    (x : ℚ)
    (u : ℚ)
  :
    l.Anchor
  :=
    let b := l.bracket x
    if b.IsClamped ∨ u < l.pharmonic b x then b.low else b.high

/-- The more likely side of `harmonic`, for replay: the engine's `phargmax`. -/
def
  phargmax
    (x : ℚ)
  :
    l.Anchor
  :=
    let b := l.bracket x
    if b.IsClamped ∨ 1 / 2 ≤ l.pharmonic b x then b.low else b.high

end Lattice
end Nlhe
