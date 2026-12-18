import Nlhe
import Nlhe.Cards.Observation.Parse

open Nlhe

/-! The engine's `isomorphism.rs` and `observation.rs` tests. Its random observations are fixed
ones here; that every relabeling lands in one class, and only relabelings do, is
`Observation.canonical_eq_iff`, proved. -/

def
  obs
    (s : String)
  :
    Observation
  :=
    (Observation.parse? s).get!

def
  iso
    (s : String)
  :
    Isomorphism
  :=
    .of (obs s)

-- false positives and false negatives, on a fixed river
#guard Permutation.all.all fun p => Isomorphism.of (p • obs "AsKh~Td9c2s7h3d") = iso "AsKh~Td9c2s7h3d"
#guard Permutation.all.any fun p => p • (iso "AsKh~Td9c2s7h3d").toObservation = obs "AsKh~Td9c2s7h3d"

#guard iso "2sKs~2d5h8cTcTh" = iso "2sKs~2h5c8dTcTd"   -- super symmetry
#guard iso "AcAd~JcTs5s" = iso "AsAh~JsTc5c"           -- pocket rank symmetry
#guard iso "TdAs~TsKsKh" = iso "TcAd~TdKdKh"           -- public rank symmetry
#guard iso "AsJh~KsJs2d" = iso "AhJd~KhJh2c"           -- offsuit backdoor
#guard iso "AsQh~KsJs2s" = iso "AdQh~KdJd2d"           -- offsuit draw
#guard iso "AdKd~QdJdTd" = iso "AsKs~QsJsTs"           -- monochrome
#guard iso "AcKc~QsJsTs" = iso "AsKs~QhJhTh"           -- antichrome
#guard iso "AcKs~QcJsTs" = iso "AdKh~QdJhTh"           -- semichrome
#guard iso "AcKd~QhJs9c" = iso "AhKs~QcJd9h"           -- polychrome
#guard iso "AcKc~QsJsTs" ≠ iso "AcKs~QsJsTs"

-- the engine's opponents_count
#guard (obs "AsKh~Td9c2s7h3d").opponents.length = 990
#guard (obs "AsKh~Td9c2s7h").opponents.length = 1035
#guard (obs "AsKh~Td9c2s").opponents.length = 1081
#guard (obs "AsKh").opponents.length = 1225

/-- Every preflop observation. -/
def
  preflop
  :
    List Observation
  :=
    (HandIterator.of 2 .empty).toList.filterMap fun pocket => Observation.ofHands? pocket .empty

-- the engine's Street::Pref.n_isomorphisms: 1,326 pockets fall into 169 classes
#guard preflop.length = 1326
#guard (preflop.filter Observation.isCanonical).length = 169
#guard preflop.all fun o => (Isomorphism.of o).toObservation.isCanonical
