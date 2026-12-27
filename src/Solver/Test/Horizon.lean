import Solver.Subgame.Subgame

/-!
Depth limits, on two streets where every seat acts once and nothing is at stake but how it plays on.
-/
namespace Solver.Test.Horizon

private structure
  Table
  where
    street : Nat := 0
    acted  : Nat := 0
  deriving DecidableEq, Hashable

@[reducible]
def
  mini
    (rivals : Nat)
  :
    Game
  :=
    {
      rivals
      State := Table
      Edge := Bool
      node := fun table ↦
        if table.street < 2 then
          if seat : table.acted < rivals + 1 then
            .seat ⟨table.acted, seat⟩
          else
            .chance 0 fun _ ↦ { street := table.street + 1 }
        else
          .over fun _ ↦ .replicate _ 0
      apply := fun table _ ↦ { table with acted := table.acted + 1 }
    }

@[reducible]
def
  code
    (rivals : Nat)
  :
    Encoding (mini rivals)
  :=
    {
      Public := Table
      Secret := Unit
      menu := fun _ ↦ ⟨#[true, false], by simp⟩
      publicOf := id
      secretOf := fun _ _ ↦ ()
    }

/-- Playing on in the `k`th way pays `k`. -/
@[reducible]
def
  source
    (rivals : Nat)
  :
    Source (mini rivals) 4
  :=
    {
      code := code rivals
      blueprint := .blank _
      price := fun _ picks _ ↦ picks.map (·.val.toFloat)
    }

@[reducible]
def
  hold
    (rivals : Nat)
  :
    Holding (mini rivals)
  :=
    {
      Hand := Unit
      hands := fun _ ↦ #[()]
      held := fun _ _ ↦ ()
      put := fun table _ _ ↦ table
      clash := fun _ _ ↦ false
    }

def
  solve
    (rivals : Nat)
    (deals  : Nat)
    (line   : List Bool)
  :
    Subgame (source rivals) (hold rivals)
  :=
    {
      entry := { hero := .ofNat _ line.length, root := ({} : Table), line }
      ranges := .replicate _ #[((), 1)]
      deals
      extra := 0
    }

/-- The last street a tree comes to. -/
partial def
  deepest
    {rivals : Nat}
  :
    Tree (Depth.code (source rivals)) → Nat
  | .over _ => 0
  | .chance kids => kids.foldl (fun top kid ↦ max top (deepest kid)) 0
  | .seat _ (seen, _) _ kids =>
    Fin.foldl _ (fun top i ↦ max top (((kids i).map (deepest ·.2)).getD 0)) seen.inner.street

/-! A solve stops at the deal it was told to. -/
#guard deepest ((solve 1 0 []).trainer.tree (Subgame.start) 0) = 0
#guard deepest ((solve 1 1 []).trainer.tree (Subgame.start) 0) = 1

/-! Three seats each learn their own pick, unseen by the rest. -/
#guard
  let learnt := ((solve 2 0 []).solve (2 ^ 9)).profile
  let seen : Table := { acted := 3 }
  (List.finRange 3).all fun seat ↦ 0.9 < (learnt.average (.pick seen seat, ())).mass.toArray[3]!

/-! A harvest needs a visit, and leaves the picks out. -/
#guard ((solve 1 0 [true]).harvest Subgame.start ()).isNone
#guard
  let subgame := solve 1 0 [true]
  ((subgame.harvest (subgame.solve (2 ^ 5)) ()).map (·.reaped.size)) = some 2

/-! Rivals are drawn along the line that was played. -/
#guard
  let subgame := solve 2 0 [true, false]
  let ledger := subgame.solve (2 ^ 8)
  let mass := fun acted ↦
    let info := (Depth.Public.game { acted }, ())
    (subgame.trainer.guide info (ledger.profile info)).toArray
  (mass 0)[1]! ≤ (mass 0)[0]! && (mass 1)[0]! ≤ (mass 1)[1]!

end Solver.Test.Horizon
