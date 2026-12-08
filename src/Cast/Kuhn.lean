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
    past   := fun _ => by
      rw [
        Example.Kuhn.past,
        apply_ite (List.map _)
      ]
      rfl

/-- Normalizing the odds of the deal changes nothing: they are odds already. -/
theorem
  current_odds
  :
    Regret.current (fun edge => (odds edge : ℝ)) = Example.Kuhn.deal
  :=
    by
    rw [← Regret.current_density Example.Kuhn.deal]
    refine congrArg Regret.current (funext (Sum.rec (fun cards => ?_) fun action => ?_))
    · simp [
        odds,
        Example.Kuhn.deal,
        apply_ite Rat.cast
      ]
    · simp [
        odds,
        Example.Kuhn.deal
      ]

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
    refine congrArg (Game.roll Example.Kuhn.deal) (funext (Sum.rec (fun cards => ?_) fun action => ?_))
    · simp [
        hand,
        Example.Kuhn.hand,
        branch,
        Example.Kuhn.branch,
        showdown,
        Example.Kuhn.showdown,
        paid,
        Tree.game,
        apply_ite Tree.game,
        apply_ite Rat.cast
      ]
      rfl
    · exact congrArg Game.leaf (funext fun player => by simp [paid, Game.paid])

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
    casts_average_solve lawful game_tree epochs spot edge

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
