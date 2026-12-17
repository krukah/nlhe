import Nlhe.Tree.Rules

universe u v w

namespace Nlhe

/-- The full game tree below a state: one subtree per legal move, down to the states with none.
It has no leaf constructor, so a value of `Tree s` exists exactly when every line of play from
`s` ends, and then there is exactly one. -/
inductive
  Tree
    {σ : Type u}
    [Rules.{u, v} σ]
  :
    σ → Type (max u v)
  where
  | node (s : σ) (kids : (m : Rules.Move s) → Tree (Rules.step s m)) : Tree s

namespace Tree

variable
  {σ : Type u}
  [Rules.{u, v} σ]

/-- The subtree a move leads to. -/
def
  kid
    {s : σ}
  :
    Tree s → (m : Rules.Move s) → Tree (Rules.step s m)
  | node _ kids => kids

/-- The game tree is unique: a state has one tree or none. -/
theorem
  unique
    {s   : σ}
    (a   : Tree s)
    (b   : Tree s)
  :
    a = b
  :=
    by
    induction a with
    | node s kids ih =>
      cases b with
      | node _ kids' => exact congrArg (node s) (funext fun m => ih m (kids' m))

instance
  {s : σ}
  :
    Subsingleton (Tree s)
  :=
    ⟨unique⟩

/-- Folds a tree bottom up: backward induction, and the shape of every counterfactual value. -/
def
  fold
    {β    : σ → Type w}
    (step : (s : σ) → ((m : Rules.Move s) → β (Rules.step s m)) → β s)
    {s    : σ}
  :
    Tree s → β s
  | node s kids => step s fun m => fold step (kids m)

/-- A tree proves its root ends. -/
theorem
  acc
    {s : σ}
    (t : Tree s)
  :
    Acc (fun (t s : σ) => ∃ m : Rules.Move s, t = Rules.step s m) s
  :=
    by
    induction t with
    | node s _ ih => exact Acc.intro s fun _ ⟨m, eq⟩ => eq ▸ ih m

/-- The tree below a state that ends. -/
noncomputable def
  ofAcc
    {s    : σ}
    (ends : Acc (fun (t s : σ) => ∃ m : Rules.Move s, t = Rules.step s m) s)
  :
    Tree s
  :=
    Acc.rec (motive := fun s _ => Tree s) (fun s _ kids => node s fun m => kids (Rules.step s m) ⟨m, rfl⟩) ends

/-- The full game tree of a terminating game, from any state. -/
def
  full
    [Terminating σ]
    (s : σ)
  :
    Tree s
  :=
    Terminating.wf.fix (C := fun s => Tree s) (fun s kids => node s fun m => kids (Rules.step s m) ⟨m, rfl⟩) s

end Tree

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
