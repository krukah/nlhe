import Nlhe.Info.Live
import Nlhe.Info.Live.UInt16
import Nlhe.Info.Live.OfList
import Nlhe.Table.Game
import Nlhe.Table.Game.Legal

namespace Nlhe

/-- The engine's `Field`: at a table of more than two, who is still in and who acts, as positions
counted from the dealer; heads-up it is empty, as the engine's zero-sized one is. -/
structure
  Field
    (n : Nat)
  where
    private ofSlot ::
    private slot  : Option (Live × Fin n)
    private sized : slot.isSome = decide (2 < n)

namespace Field

variable
  {n : Nat}

/-- The engine's `Field::new`; heads-up it keeps nothing. -/
def
  new
    (live : Live)
    (hero : Fin n)
  :
    Field n
  :=
    if multi : 2 < n then ⟨some (live, hero), by simp [multi]⟩ else ⟨none, by simp [multi]⟩

/-- Who is still in: every position heads-up, where a fold ends the hand. -/
def
  live
    (f : Field n)
  :
    Live
  :=
    (f.slot.map Prod.fst).getD (Live.ofList (List.range n))

/-- Who acts; heads-up the field does not say. -/
def
  hero
    (f : Field n)
  :
    Option (Fin n)
  :=
    f.slot.map Prod.snd

def
  count
    (f : Field n)
  :
    Nat
  :=
    f.live.count

theorem
  live_new
    (multi : 2 < n)
    (live  : Live)
    (hero  : Fin n)
  :
    (new live hero : Field n).live = live
  :=
    by
    simp [new, multi, Field.live]

theorem
  hero_new
    (multi : 2 < n)
    (live  : Live)
    (hero  : Fin n)
  :
    (new live hero : Field n).hero = some hero
  :=
    by
    simp [new, multi, Field.hero]

/-- Heads-up there is one field. -/
theorem
  eq_of_le_two
    (few : n ≤ 2)
    (a   : Field n)
    (b   : Field n)
  :
    a = b
  :=
    by
    obtain ⟨sa, ha⟩ := a
    obtain ⟨sb, hb⟩ := b
    have : ¬2 < n := by omega
    simp only [this, decide_false, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at ha hb
    subst ha hb
    rfl

/-- At a table of more than two, a field is who is in and who acts. -/
def
  equivProd
    (multi : 2 < n)
  :
    Field n ≃ Live × Fin n
  where
    toFun f := f.slot.get (by
      rw [f.sized]
      simp [multi])
    invFun x := new x.1 x.2
    left_inv f := by
      obtain ⟨slot, sized⟩ := f
      cases slot with
      | none => simp [multi] at sized
      | some _ => simp [new, multi]
    right_inv x := by simp [new, multi]

/-- The engine's `i32::from(field)`: hero above the live mask; zero heads-up. -/
def
  toInt32
    (f : Field n)
  :
    Int32
  :=
    match f.slot with
    | none => 0
    | some (live, hero) => (hero.val.toInt32 <<< 16) ||| live.toUInt16.toUInt32.toInt32

instance
  :
    DecidableEq (Field n)
  :=
    fun a b =>
      decidable_of_iff (a.slot = b.slot) ⟨fun h => by
        obtain ⟨sa, ha⟩ := a
        obtain ⟨sb, hb⟩ := b
        simp only at h
        subst h
        rfl, fun h => h ▸ rfl⟩

/-- Heads-up the empty field; otherwise nobody in, seat zero to act. -/
instance
  :
    Inhabited (Field n)
  :=
    ⟨if multi : 2 < n then new default ⟨0, by omega⟩ else ⟨none, by simp [multi]⟩⟩

instance
  :
    Repr (Field n)
  :=
    ⟨fun f _ => repr (f.live, f.hero)⟩

end Field

/-- The field at `g`: seats not folded, and the seat to act, counted from the dealer. Heads-up it
is empty, and nothing is computed. Off a choice it names the first seat still in, or, if none is,
the seat the action points at. -/
def
  Game.field
    {n : Nat}
    (g : Game n)
  :
    Field n
  :=
    if n ≤ 2 then default else
    let offset (i : Fin n) : Fin n := ⟨(i.val + n - g.dealer.val) % n, Nat.mod_lt _ g.dealer.pos⟩
    let seated := ((List.finRange n).filter fun i => (g.seat i).state != .folding).map offset
    let hero :=
      match g.turn with
      | .choice i => offset i
      | _ => (seated.min?).getD (offset g.actorIdx)
    .new (Live.ofList (seated.map Fin.val)) hero

end Nlhe
