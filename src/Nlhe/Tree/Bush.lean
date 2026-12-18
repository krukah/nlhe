import Nlhe.Tree.Tree

universe u v w

namespace Nlhe

/-- A game tree cut off at a frontier: `stop` leaves a state unexpanded. Exists for every game,
ending or not, and is what a depth-limited solve walks. -/
inductive
  Bush
    {σ : Type u}
    [Rules.{u, v} σ]
  :
    σ → Type (max u v)
  where
  | stop (s : σ) : Bush s
  | node (s : σ) (kids : (m : Rules.Move s) → Bush (Rules.step s m)) : Bush s

namespace Bush

variable
  {σ : Type u}
  [Rules.{u, v} σ]

/-- Every line of play, `depth` moves deep. -/
def
  grow
  :
    Nat → (s : σ) → Bush s
  | 0, s => stop s
  | depth + 1, s => node s fun m => grow depth (Rules.step s m)

/-- A full tree, cut at `depth`. -/
def
  ofTree
    {s : σ}
  :
    Nat → Tree s → Bush s
  | 0, _ => stop s
  | depth + 1, .node _ kids => node s fun m => ofTree depth (kids m)

/-- Cutting the full tree is growing from its root: the bush never needed the proof of
termination the tree carries. -/
theorem
  ofTree_eq_grow
    (depth : Nat)
    {s     : σ}
    (t     : Tree s)
  :
    ofTree depth t = grow depth s
  :=
    by
    induction depth generalizing s with
    | zero =>
      cases t
      rfl
    | succ depth ih =>
      cases t with
      | node s kids => exact congrArg (node s) (funext fun m => ih (kids m))

end Bush

end Nlhe
