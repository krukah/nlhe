import Nlhe.History.Arrangement
import Nlhe.History.Arrangement.Street
import Nlhe.History.Arrangement.Parts

namespace Nlhe

namespace Arrangement

/-- The board low to high, the identity order: the engine's `From<Observation>`. -/
def
  ofObservation
    (o : Observation)
  :
    Arrangement
  :=
    ⟨o, .identity _⟩

@[simp]
theorem
  observation_ofObservation
    (o : Observation)
  :
    (ofObservation o).observation = o
  :=
    rfl

/-- Every suit relabelled, order kept: the engine's `permute_by`. -/
def
  permuteBy
    (a : Arrangement)
    (p : Permutation)
  :
    Arrangement
  :=
    ofParts (p • a.pocket) (a.board.permute p) (by
      rw [Hole.toHand_smul, Board.toHand_permute, Observation.image_overlaps]
      exact a.apart)

@[simp]
theorem
  observation_permuteBy
    (a : Arrangement)
    (p : Permutation)
  :
    (a.permuteBy p).observation = p • a.observation
  :=
    Observation.ext rfl (Board.toHand_permute _ _)

/-- Each part low to high: the engine's `normalize_sorts`. -/
def
  normalizeSorts
    (a : Arrangement)
  :
    Arrangement
  :=
    ofObservation a.observation

/-- Suits relabelled to the observation's canonical ones: the engine's `normalize_suits`. -/
def
  normalizeSuits
    (a : Arrangement)
  :
    Arrangement
  :=
    a.permuteBy a.observation.relabeling

/-- Canonical suits, then each street low to high: the engine's `canonical`. -/
def
  canonical
    (a : Arrangement)
  :
    Arrangement
  :=
    let suited := a.normalizeSuits
    ofParts suited.pocket suited.board.sortStreets (by
      rw [Board.toHand_sortStreets]
      exact suited.apart)

@[simp]
theorem
  observation_canonical
    (a : Arrangement)
  :
    a.canonical.observation = a.observation.relabeling • a.observation
  :=
    (Observation.ext (a := a.canonical.observation) (b := a.normalizeSuits.observation) rfl
      (Board.toHand_sortStreets _)).trans (observation_permuteBy _ _)


/-- The engine's default: the lowest hole and no board. -/
instance
  :
    Inhabited Arrangement
  :=
    ⟨ofObservation default⟩

end Arrangement
end Nlhe
