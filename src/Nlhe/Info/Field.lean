import Nlhe.Info.Live
import Nlhe.Table.Game

namespace Nlhe

/-- The engine's `Field`: at a table of more than two, who is still in and who acts, as positions
counted from the dealer; heads-up it is empty, as the engine's zero-sized one is. -/
structure Field (n : Nat) where
  private ofSlot ::
  private slot : Option (Live × Nat)
  private sized : slot.isSome = decide (2 < n)

namespace Field

variable {n : Nat}

/-- The engine's `Field::new`; heads-up it keeps nothing. -/
def new (live : Live) (hero : Nat) : Field n :=
  if multi : 2 < n then ⟨some (live, hero), by simp [multi]⟩ else ⟨none, by simp [multi]⟩

/-- Who is still in: every position heads-up. -/
def live (f : Field n) : Live := (f.slot.map Prod.fst).getD (Live.ofList (List.range n))

/-- Who acts: position zero heads-up. -/
def hero (f : Field n) : Nat := (f.slot.map Prod.snd).getD 0

def count (f : Field n) : Nat := f.live.count

theorem live_new (multi : 2 < n) (live : Live) (hero : Nat) : (new live hero : Field n).live = live := by
  simp [new, multi, Field.live]

theorem hero_new (multi : 2 < n) (live : Live) (hero : Nat) : (new live hero : Field n).hero = hero := by
  simp [new, multi, Field.hero]

theorem eq_of_le_two (few : n ≤ 2) (a b : Field n) : a = b := by
  obtain ⟨sa, ha⟩ := a; obtain ⟨sb, hb⟩ := b
  have : ¬2 < n := by omega
  simp only [this, decide_false, Option.isSome_eq_false_iff, Option.isNone_iff_eq_none] at ha hb
  subst ha hb; rfl

/-- The engine's `i32::from(field)`: hero above the live mask; zero heads-up. -/
def toInt32 (f : Field n) : Int32 :=
  match f.slot with
  | none => 0
  | some (live, hero) => (hero.toInt32 <<< 16) ||| live.toUInt16.toUInt32.toInt32

instance : DecidableEq (Field n) := fun a b =>
  decidable_of_iff (a.slot = b.slot) ⟨fun h => by
    obtain ⟨sa, ha⟩ := a; obtain ⟨sb, hb⟩ := b
    simp only at h; subst h; rfl, fun h => h ▸ rfl⟩

instance : Inhabited (Field n) := ⟨new default 0⟩

instance : Repr (Field n) := ⟨fun f _ => repr (f.live, f.hero)⟩

end Field

/-- The field at `g`: seats not folded, and the seat to act, counted from the dealer. Heads-up it
is empty, and nothing is computed. -/
def Game.field {n : Nat} (g : Game n) : Field n :=
  if n ≤ 2 then default else
  let offset (i : Nat) := (i + n - g.dealer.val) % n
  let live := Live.ofList (((List.finRange n).filter fun i => (g.seat i).state != .folding).map fun i => offset i)
  let hero :=
    match g.turn with
    | .choice i => offset i.val
    | _ => live.seats.headD 0
  .new live hero

end Nlhe
