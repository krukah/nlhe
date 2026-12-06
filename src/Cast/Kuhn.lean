import Mccfr.Compute.Solve
import Mccfr.Example.Kuhn.Recall
import Compute.Kuhn
namespace Compute.Kuhn

/-- The rational rules of Kuhn poker list the library's Kuhn poker. -/
theorem
  lawful
  :
    rules.Lawful Example.Kuhn.past
  where
    infos  := by
      decide
    edges  := fun term => by
      simp [
        rules,
        Fintype.sum_sum_type,
        Fintype.sum_prod_type,
        Fin.sum_univ_three
      ]
      ring
    menus  := fun spot term => by
      rw [Example.Kuhn.sum_menu]
      simp [rules]
      rfl
    player := fun _ => rfl
    past   := fun spot => by
      rw [Example.Kuhn.past]
      simp only [rules]
      split_ifs
      · rfl
      · rfl

/-- A rational payment, cast, is the payment of the cast amount. -/
theorem
  game_paid
    (amount : Rat)
  :
    (Tree.leaf (paid amount) : Tree Example.Kuhn.Spot Example.Kuhn.Edge (Fin 2)).game =
    Game.leaf (Example.Kuhn.paid (amount : ℝ))
  :=
    by
    refine congrArg Game.leaf (funext fun player => ?_)
    rw [
      paid,
      Example.Kuhn.paid
    ]
    split_ifs
    · rfl
    · exact Rat.cast_neg amount

/-- A rational showdown, cast, is the showdown for the cast stake. -/
theorem
  game_showdown
    (stake : Rat)
    (mine  : Fin 3)
    (hers  : Fin 3)
  :
    (showdown stake mine hers).game = Example.Kuhn.showdown (stake : ℝ) mine hers
  :=
    by
    rw [
      showdown,
      Example.Kuhn.showdown,
      game_paid
    ]
    split_ifs
    · rfl
    · rw [Rat.cast_neg]

/-- A rational decision, cast, is the decision between the cast subtrees. -/
theorem
  game_branch
    (spot   : Example.Kuhn.Spot)
    (passed : Tree Example.Kuhn.Spot Example.Kuhn.Edge (Fin 2))
    (betted : Tree Example.Kuhn.Spot Example.Kuhn.Edge (Fin 2))
  :
    (branch spot passed betted).game = Example.Kuhn.branch spot passed.game betted.game
  :=
    congrArg (Game.move spot) (funext fun _ => apply_ite Tree.game _ _ _)

/-- A rational deal, played out and cast, is the library's. -/
theorem
  game_hand
    (mine : Fin 3)
    (hers : Fin 3)
  :
    (hand mine hers).game = Example.Kuhn.hand mine hers
  :=
    by
    simp only [
      hand,
      Example.Kuhn.hand,
      game_branch,
      game_showdown,
      game_paid,
      Rat.cast_neg,
      Rat.cast_one,
      Rat.cast_ofNat
    ]

/-- The rational odds of the deal, cast, are the library's. -/
theorem
  cast_odds
    (edge : Example.Kuhn.Edge)
  :
    (odds edge : ℝ) = Example.Kuhn.deal.density edge
  :=
    by
    rw [
      Example.Kuhn.deal,
      Simplex.density_mk
    ]
    obtain cards | action := edge
    · rw [odds]
      simp only [Sum.elim_inl]
      split_ifs
      · exact Rat.cast_zero
      · simp
    · exact Rat.cast_zero

/-- Normalizing the odds of the deal changes nothing: they are odds already. -/
theorem
  current_odds
  :
    Regret.current (fun edge => (odds edge : ℝ)) = Example.Kuhn.deal
  :=
    by
    rw [funext cast_odds]
    exact Regret.current_density Example.Kuhn.deal

/-- The rational tree of Kuhn poker, cast, is the library's Kuhn poker. -/
theorem
  game_tree
  :
    tree.game = Example.Kuhn.extensive.game
  :=
    by
    rw [
      tree,
      Tree.game,
      current_odds
    ]
    refine congrArg (Game.roll Example.Kuhn.deal) (funext fun edge => ?_)
    obtain cards | action := edge
    · exact game_hand cards.1 cards.2
    · exact (game_paid 0).trans (congrArg (fun amount => Game.leaf (Example.Kuhn.paid amount)) Rat.cast_zero)

/-- What `lake exe kuhn` computes is the library's CFR [Zinkevich et al. 2007] on Kuhn poker [Kuhn 1950]: the
rational memory after any number of epochs, cast to the reals, is `Example.Kuhn.extensive.solve`, in regret and in
weight, at every action of every infoset. -/
theorem
  cast_solve
    (epochs : ℕ)
    (spot   : Example.Kuhn.Spot)
    (edge   : Menu spot)
  :
    (((solve rules tree epochs).regret.get spot edge.1 : Rat) : ℝ) =
    (Example.Kuhn.extensive.solve epochs).regret spot edge ∧
    (((solve rules tree epochs).weight.get spot edge.1 : Rat) : ℝ) =
    (Example.Kuhn.extensive.solve epochs).weight spot edge
  :=
    ⟨(casts_solve lawful game_tree epochs).regret spot edge, (casts_solve lawful game_tree epochs).weight spot edge⟩

/-- The average strategy `lake exe kuhn` reports on is the library's average strategy. -/
theorem
  cast_average
    (epochs : ℕ)
    (spot   : Example.Kuhn.Spot)
    (edge   : Menu spot)
  :
    ((((solve rules tree epochs).average rules).get spot edge.1 : Rat) : ℝ) =
    ((Example.Kuhn.extensive.solve epochs).average spot).density edge
  :=
    cast_average_solve lawful game_tree epochs spot edge

/-- The value `lake exe kuhn` prints is Kuhn poker's value under the library's average strategy. -/
theorem
  cast_value
    (epochs : ℕ)
    (player : Fin 2)
  :
    ((tree.value rules ((solve rules tree epochs).average rules).get player : Rat) : ℝ) =
    Example.Kuhn.extensive.game.value (Example.Kuhn.extensive.solve epochs).average player
  :=
    cast_value_average lawful game_tree epochs player

end Compute.Kuhn
