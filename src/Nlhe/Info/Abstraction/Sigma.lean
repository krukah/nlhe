import Nlhe.Info.Abstraction

namespace Nlhe

namespace Abstraction

private theorem
  sigma_eq
    {s      : Street}
    {t      : Street}
    (street : t = s)
    {v      : Nat}
    {p      : v < t.nAbstractions}
    {i      : Fin s.nAbstractions}
    (index  : v = i.val)
  :
    (⟨t, ⟨v, p⟩⟩ : Σ s : Street, Fin s.nAbstractions) = ⟨s, i⟩
  :=
    by
    subst street index
    rfl

/-- Buckets are a street and an index below its count. -/
def
  equivSigma
  :
    Abstraction ≃ Σ s : Street, Fin s.nAbstractions
  where
    toFun a := ⟨a.street, a.index⟩
    invFun x := mk x.1 x.2
    left_inv _ := ext (street_mk _ _) (val_index_mk _ _)
    right_inv := fun ⟨s, i⟩ => sigma_eq (street_mk s i) (val_index_mk s i)

end Abstraction
end Nlhe
