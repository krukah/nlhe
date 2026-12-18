import Nlhe.Info.Path

namespace Nlhe

namespace Path

variable
  {w : Nat}

/-- Paths are lists of edges that fit. -/
def
  equivList
  :
    Path w ≃ {edges : List Edge // edges.length ≤ capacity w}
  where
    toFun p := ⟨p.toList, p.length_toList_le⟩
    invFun l := ofList l.val
    left_inv := ofList_toList
    right_inv l := Subtype.ext (toList_ofList_of_le l.property)

instance
  :
    EmptyCollection (Path w)
  :=
    ⟨ofList []⟩

instance
  :
    Inhabited (Path w)
  :=
    ⟨∅⟩

/-- Iterates the edges oldest first. -/
instance
  {m : Type → Type}
  [Monad m]
  :
    ForIn m (Path w) Edge
  :=
    ⟨fun p init f => ForIn.forIn p.toList init f⟩

instance
  :
    Membership Edge (Path w)
  :=
    ⟨fun p e => e ∈ p.toList⟩

instance
  :
    ToString (Path w)
  :=
    ⟨fun p => "/".intercalate (p.toList.map toString)⟩

instance
  :
    Repr (Path w)
  :=
    ⟨fun p _ => repr p.toList⟩

end Path
end Nlhe
