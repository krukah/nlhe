import Nlhe.Cards.Board
import Nlhe.Cards.Board.Cards
import Nlhe.Cards.Board.Street
import Nlhe.Cards.Board.Seq
import Nlhe.Cards.Permutation.Image

namespace Nlhe

namespace Board

/-- Every card relabelled, order kept: the engine's `permute_by` on a board. -/
def
  permute
    (p : Permutation)
    (b : Board)
  :
    Board
  :=
    ofValid (b.toList.map p.act) ((List.nodup_map_iff p.act_injective).mpr b.nodup_toList)
      (by
        rw [List.length_map]
        exact b.spec.2.1)

@[simp]
theorem
  toList_permute
    (p : Permutation)
    (b : Board)
  :
    (b.permute p).toList = b.toList.map p.act
  :=
    toList_ofValid _ _ _

theorem
  toHand_permute
    (p : Permutation)
    (b : Board)
  :
    (b.permute p).toHand = p.image b.toHand
  :=
    by
    apply Hand.toFinset_injective
    rw [
      toHand_eq,
      toHand_eq,
      toList_permute,
      Permutation.toFinset_image,
      Hand.toFinset_ofList,
      Hand.toFinset_ofList
    ]
    ext c
    simp

/-- The same cards in another order of the same length. -/
def
  reorder
    (b    : Board)
    (l    : List Card)
    (perm : l.Perm b.toList)
  :
    Board
  :=
    ofValid l (perm.nodup_iff.mpr b.nodup_toList) (by
      rw [perm.length_eq]
      exact b.spec.2.1)

theorem
  toHand_reorder
    (b    : Board)
    (l    : List Card)
    (perm : l.Perm b.toList)
  :
    (b.reorder l perm).toHand = b.toHand
  :=
    by
    apply Hand.toFinset_injective
    rw [
      toHand_eq,
      toHand_eq,
      reorder,
      toList_ofValid,
      Hand.toFinset_ofList,
      Hand.toFinset_ofList
    ]
    exact List.toFinset_eq_of_perm _ _ perm

/-- Each street's cards low to high, streets in order: only the flop has more than one. -/
def
  sortStreets
    (b : Board)
  :
    Board
  :=
    b.reorder ((b.toList.take 3).mergeSort (fun x y => x.index ≤ y.index) ++ b.toList.drop 3)
      (((List.mergeSort_perm _ _).append_right _).trans (by rw [List.take_append_drop]))

@[simp]
theorem
  toHand_sortStreets
    (b : Board)
  :
    b.sortStreets.toHand = b.toHand
  :=
    toHand_reorder _ _ _

theorem
  sized_toHand
    (b : Board)
  :
    (Street.ofBoard? b.toHand.size).isSome
  :=
    by
    rw [toHand, size_hand]
    exact b.spec.2.1

end Board
end Nlhe
