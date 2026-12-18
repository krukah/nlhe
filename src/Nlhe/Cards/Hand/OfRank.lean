import Nlhe.Cards.Hand.Suit

namespace Nlhe

namespace Hand

private def
  rankWord
    (r : Rank)
  :
    UInt64
  :=
    0xF <<< (4 * r.toFin.val).toUInt64

private theorem
  rankWord_small
  :
    ∀ r, (rankWord r).toNat < 2 ^ 52
  :=
    by
    decide

private theorem
  rankWord_testBit
  :
    ∀ i : Fin 52, ∀ r, (rankWord r).toNat.testBit i = decide ((Card.ofIndex i).rank = r)
  :=
    by
    decide

/-- The four cards of a rank: the engine's `u64::from(rank)`. -/
def
  ofRank
    (r : Rank)
  :
    Hand
  :=
    ⟨rankWord r, rankWord_small r⟩


@[simp]
theorem
  contains_ofRank
    (r : Rank)
    (c : Card)
  :
    (ofRank r).contains c = decide (c.rank = r)
  :=
    by
    simpa [contains_eq, ofRank] using rankWord_testBit c.index r


@[simp]
theorem
  toFinset_ofRank
    (r : Rank)
  :
    (ofRank r).toFinset = Finset.univ.filter (·.rank = r)
  :=
    by
      ext
      simp

end Hand
end Nlhe
