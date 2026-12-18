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
    let lo := l.scalar b.lo
    let hi := l.scalar b.hi
    (hi - x) * (1 + lo) / ((hi - lo) * (1 + x))

/-- Between two nonnegative anchors the lower one's pseudo-harmonic chance is a probability. -/
theorem
  pharmonic_mem_Icc
    {b        : l.Bracket}
    {x        : ℚ}
    (nonneg   : 0 ≤ l.scalar b.lo)
    (above    : l.scalar b.lo ≤ x)
    (below    : x ≤ l.scalar b.hi)
    (distinct : l.scalar b.lo < l.scalar b.hi)
  :
    l.pharmonic b x ∈ Set.Icc 0 1
  :=
    by
    simp only [pharmonic]
    have den : 0 < (l.scalar b.hi - l.scalar b.lo) * (1 + x) := by nlinarith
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
    if b.IsClamped ∨ u < l.pharmonic b x then b.lo else b.hi

/-- The more likely side of `harmonic`, for replay: the engine's `phargmax`. -/
def
  phargmax
    (x : ℚ)
  :
    l.Anchor
  :=
    let b := l.bracket x
    if b.IsClamped ∨ 1 / 2 ≤ l.pharmonic b x then b.lo else b.hi

end Lattice
end Nlhe
