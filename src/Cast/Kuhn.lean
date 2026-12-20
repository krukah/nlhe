import Mccfr.Compute.CfrVanilla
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
  matching_odds
  :
    Regret.matching (fun edge => (odds edge : ℝ)) = Example.Kuhn.deal
  :=
    (congrArg Regret.matching (funext (Sum.rec (fun _ => by simp [odds, Example.Kuhn.deal, apply_ite Rat.cast])
      fun _ => by simp [odds, Example.Kuhn.deal]))).trans (Regret.matching_density _)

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
      matching_odds
    ]
    refine congrArg (Game.roll Example.Kuhn.deal) (funext (Sum.rec (fun cards => ?_) fun action =>
      congrArg Game.leaf (funext fun player => by simp [paid, Game.paid])))
    simp [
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

/-- What `lake exe kuhn` computes is the library's CFR [Zinkevich et al. 2007] on Kuhn poker [Kuhn 1950]: the
rational memory after any number of epochs, cast to the reals, is `Example.Kuhn.extensive.cfrVanilla`, in regret and in
weight, at every action of every infoset. -/
theorem
  cast_cfrVanilla
    (epochs : ℕ)
    (spot   : Example.Kuhn.Spot)
    (edge   : Menu spot)
  :
    (((cfrVanilla rules tree epochs).regret.get spot edge.1 : ℚ) : ℝ) =
    (Example.Kuhn.extensive.cfrVanilla epochs).regret spot edge ∧
    (((cfrVanilla rules tree epochs).weight.get spot edge.1 : ℚ) : ℝ) =
    (Example.Kuhn.extensive.cfrVanilla epochs).weight spot edge
  :=
    ⟨(casts_cfrVanilla lawful game_tree epochs).regret spot edge,
     (casts_cfrVanilla lawful game_tree epochs).weight spot edge⟩

/-- The average strategy `lake exe kuhn` reports on is the library's average strategy. -/
theorem
  cast_averageStrategy
    (epochs : ℕ)
    (spot   : Example.Kuhn.Spot)
    (edge   : Menu spot)
  :
    ((((cfrVanilla rules tree epochs).averageStrategy rules).get spot edge.1 : ℚ) : ℝ) =
    ((Example.Kuhn.extensive.cfrVanilla epochs).averageStrategy spot).density edge
  :=
    casts_averageStrategy_cfrVanilla lawful game_tree epochs spot edge

/-- The value `lake exe kuhn` prints is Kuhn poker's value under the library's average strategy. -/
theorem
  cast_value
    (epochs : ℕ)
    (player : Fin 2)
  :
    ((tree.value rules ((cfrVanilla rules tree epochs).averageStrategy rules).get player : ℚ) : ℝ) =
    Example.Kuhn.extensive.game.value (Example.Kuhn.extensive.cfrVanilla epochs).averageStrategy player
  :=
    cast_value_averageStrategy lawful game_tree epochs player

end Compute.Kuhn
