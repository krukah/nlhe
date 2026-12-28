import Nlhe.Cards.Permutation
import Nlhe.Cards.Permutation.Group

namespace Nlhe

namespace Permutation


/-- The relabeling as a permutation of `Suit`. -/
def
  toPerm
    (p : Permutation)
  :
    Equiv.Perm Suit
  :=
    ⟨p.map, p.inverse.map, map_inverse p, map_map_inverse p⟩

theorem
  toPerm_injective
  :
    Function.Injective toPerm
  :=
    fun _ _ same =>
      ext fun suit => congrArg (fun σ : Equiv.Perm Suit => σ suit) same

/-- `toPerm` as a group homomorphism. -/
def
  toPermHom
  :
    Permutation →* Equiv.Perm Suit
  where
    toFun    := toPerm
    map_one' := Equiv.ext map_one
    map_mul' p q := Equiv.ext (map_mul p q)

def
  equivFin
  :
    Permutation ≃ Fin 24
  :=
    ⟨index, mk, fun _ => rfl, fun _ => rfl⟩

instance
  :
    Fintype Permutation
  :=
    Fintype.ofEquiv _ equivFin.symm

theorem
  toPerm_bijective
  :
    Function.Bijective toPerm
  :=
    by
    refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨toPerm_injective, ?_⟩
    rw [Fintype.card_perm, Suit.card, Fintype.card_congr equivFin, Fintype.card_fin]
    rfl

theorem
  mem_all
  :
    ∀ p : Permutation, p ∈ all
  :=
    by
    intro ⟨i⟩
    revert i
    decide

theorem
  map_eq_table
    (p : Permutation)
    (u : Suit)
  :
    p.map u = (table[p.index.val]'p.index.isLt)[u.toFin.val]'u.toFin.isLt
  :=
    rfl

/-- A row of the table matches the images exactly when the relabeling sends each suit to its
image. -/
theorem
  row_beq_iff
    (p : Permutation)
    (f : Suit → Suit)
  :
    (table[p.index.val]'p.index.isLt == Vector.ofFn fun i => f (Suit.ofFin i)) = true ↔ ∀ u, p.map u = f u
  :=
    by
    rw [beq_iff_eq, Vector.ext_iff]
    constructor
    · intro same u
      have := same u.toFin.val u.toFin.isLt
      rw [Vector.getElem_ofFn] at this
      rw [map_eq_table, this]
      simp
    · intro maps i lt
      rw [Vector.getElem_ofFn]
      have := maps (Suit.ofFin ⟨i, lt⟩)
      rw [map_eq_table] at this
      simpa only [Suit.toFin_ofFin] using this

/-- The relabeling with the given images, when they are four distinct suits. -/
theorem
  ofImages?_ofFn
    (f   : Suit → Suit)
    (inj : Function.Injective f)
  :
    ∃ p, ofImages? (Vector.ofFn fun i => f (Suit.ofFin i)) = some p ∧ ∀ u, p.map u = f u
  :=
    by
    obtain ⟨p, same⟩ := toPerm_bijective.2 (Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj))
    have maps : ∀ u, p.map u = f u := fun u => congrArg (fun σ : Equiv.Perm Suit => σ u) same
    cases found : ofImages? (Vector.ofFn fun i => f (Suit.ofFin i)) with
    | none =>
      rw [ofImages?, List.find?_eq_none] at found
      exact absurd ((row_beq_iff p f).mpr maps) (by simpa using found p (mem_all p))
    | some q =>
      refine ⟨q, rfl, (row_beq_iff q f).mp ?_⟩
      rw [ofImages?] at found
      have holds := List.find?_some found
      exact holds

/-- The twenty-four relabelings are the permutation group of the suits. -/
noncomputable def
  equivPerm
  :
    Permutation ≃* Equiv.Perm Suit
  :=
    MulEquiv.ofBijective toPermHom toPerm_bijective

end Permutation
end Nlhe
