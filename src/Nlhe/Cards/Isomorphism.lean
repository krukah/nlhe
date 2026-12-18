import Nlhe.Cards.Observation
import Mathlib.GroupTheory.GroupAction.Defs
import Nlhe.Cards.Observation.Position
import Nlhe.Cards.Observation.Canonical

/-!
# Isomorphism

Suits are interchangeable, so an observation matters only up to relabeling its suits. The engine
picks one representative per class: it sorts the suits by a summary of what each holds and sends
the `i`-th suit in that order to `Suit i`.

That summary, the `stat` of a suit, is how many pocket and board cards it holds and their lowest
and highest ranks. It does not determine the ranks in general, but it does whenever two suits tie:
a pocket part holds at most two cards, and two suits with equal board parts of three or more
would need six board cards. That is why the representative is the same for the whole class
(`canonical_smul`), and it is the whole argument.
-/

namespace Nlhe

namespace Observation

end Observation

/-- A suit-relabeling class of observations, held as its canonical member: the engine's
`Isomorphism`. -/
structure
  Isomorphism
  where
    private mk ::
    private observation : Observation
    fixed       : observation.canonical = observation

namespace Isomorphism

/-- The class of an observation: the engine's `Isomorphism::from(observation)`. -/
def
  «of»
    (o : Observation)
  :
    Isomorphism
  :=
    ⟨o.canonical, o.canonical_canonical⟩

/-- The canonical member: the engine's `Observation::from(isomorphism)`. -/
def
  toObservation
    (i : Isomorphism)
  :
    Observation
  :=
    i.observation

@[simp]
theorem
  toObservation_of
    (o : Observation)
  :
    (Isomorphism.of o).toObservation = o.canonical
  :=
    rfl

theorem
  canonical_toObservation
    (i : Isomorphism)
  :
    i.toObservation.canonical = i.toObservation
  :=
    i.fixed

@[ext]
theorem
  ext
    {a    : Isomorphism}
    {b    : Isomorphism}
    (same : a.toObservation = b.toObservation)
  :
    a = b
  :=
    by
    cases a
    cases b
    cases same
    rfl

instance
  :
    DecidableEq Isomorphism
  :=
    fun a b =>
      if same : a.toObservation = b.toObservation then isTrue (ext same)
      else isFalse fun eq => same (eq ▸ rfl)

@[simp]
theorem
  of_toObservation
    (i : Isomorphism)
  :
    Isomorphism.of i.toObservation = i
  :=
    ext i.canonical_toObservation

theorem
  of_eq_of_iff
    {a : Observation}
    {b : Observation}
  :
    Isomorphism.of a = Isomorphism.of b ↔ ∃ p : Permutation, p • a = b
  :=
    ⟨fun same => Observation.canonical_eq_iff.mp (congrArg toObservation same),
      fun rel => ext (Observation.canonical_eq_iff.mpr rel)⟩

/-- The classes are the orbits of the relabelings. -/
def
  equivOrbits
  :
    Isomorphism ≃ MulAction.orbitRel.Quotient Permutation Observation
  where
    toFun i := Quotient.mk _ i.toObservation
    invFun   := Quotient.lift Isomorphism.of fun a b rel => by
      obtain ⟨p, moved⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp rel)
      exact (of_eq_of_iff.mpr ⟨p, moved⟩).symm
    left_inv := of_toObservation
    right_inv q := Quotient.inductionOn q fun o =>
      Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit_iff.mpr ⟨Observation.relabeling o, rfl⟩))

/-- Canonical observations are the classes. -/
def
  equivCanonical
  :
    Isomorphism ≃ {o : Observation // o.isCanonical = true}
  where
    toFun i := ⟨i.toObservation, Observation.isCanonical_iff.mpr i.canonical_toObservation⟩
    invFun o := ⟨o.1, Observation.isCanonical_iff.mp o.2⟩
    left_inv _ := rfl
    right_inv _ := rfl

/-- For proofs only. -/
noncomputable instance
  :
    Fintype Isomorphism
  :=
    Fintype.ofEquiv _ equivCanonical.symm

/-- The street of the class. -/
def
  street
    (i : Isomorphism)
  :
    Street
  :=
    i.toObservation.street

instance
  :
    ToString Isomorphism
  :=
    ⟨fun i => toString i.toObservation⟩

instance
  :
    Repr Isomorphism
  :=
    ⟨fun i _ => toString i⟩

end Isomorphism

end Nlhe
