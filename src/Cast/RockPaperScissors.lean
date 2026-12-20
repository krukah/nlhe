import Mccfr.Compute.CfrVanilla
import Mccfr.Normal.Reward.Game
import Mccfr.Example.RockPaperScissors.Weighted
import Compute.RockPaperScissors
namespace Compute.RockPaperScissors

/-- The rational rules list the library's matrix game, whatever its rewards. -/
theorem
  lawful
    (reward : Normal.Reward (Fin 3) (Fin 3))
  :
    rules.Lawful reward.extensive.past
  where
    infos  := by
      decide
    edges  := fun term => by
      simp [
        rules,
        Fintype.sum_sum_type,
        Fin.sum_univ_three
      ]
      ring
    menus  := fun turn term => by
      rw [Finset.sum_coe_sort (Info.menu turn) term]
      simp [
        rules,
        Info.menu,
        Normal.Turn.menu,
        apply_ite (List.map term),
        apply_ite List.sum,
        add_assoc,
        apply_ite (fun menu => Finset.sum menu term),
        Fin.sum_univ_three
      ]
    player := fun _ => rfl
    past   := fun _ => rfl

/-- At a row and a column, the rational tree pays what the matrix does. -/
theorem
  paid_rows
    (reward : Fin 3 → Fin 3 → ℚ)
    (row    : Menu (Normal.Turn.row : Normal.Turn (Fin 3) (Fin 3)))
    (col    : Menu (Normal.Turn.col : Normal.Turn (Fin 3) (Fin 3)))
  :
    paid reward row.1 col.1 = reward (Normal.Turn.rows.symm row) (Normal.Turn.cols.symm col)
  :=
    by
    rw [
      ← Normal.Turn.rows.apply_symm_apply row,
      ← Normal.Turn.cols.apply_symm_apply col,
      Normal.Turn.val_rows,
      Normal.Turn.val_cols,
      Equiv.symm_apply_apply,
      Equiv.symm_apply_apply
    ]
    rfl

/-- The rational tree of a matrix game, cast, is the library's tree of the cast matrix. -/
theorem
  game_tree
    (reward : Fin 3 → Fin 3 → ℚ)
  :
    (tree reward).game =
    (Normal.Reward.extensive (Row := Fin 3) (Col := Fin 3) fun row col => (reward row col : ℝ)).game
  :=
    by
    rw [
      tree,
      Tree.game
    ]
    refine congrArg (Game.move Normal.Turn.row) (funext fun row => ?_)
    rw [Tree.game]
    refine congrArg (Game.move Normal.Turn.col) (funext fun col => ?_)
    rw [Tree.game]
    refine congrArg Game.leaf (funext fun player => ?_)
    simp [
      Game.paid,
      paid_rows,
      apply_ite Rat.cast
    ]

/-- The rational weighted rewards, cast, are the library's. -/
theorem
  cast_weighted
  :
    (fun row col => (weighted row col : ℝ)) = Example.RockPaperScissors.Weighted.reward
  :=
    funext fun row => funext fun col => by
      simp [
        weighted,
        beats,
        Example.RockPaperScissors.Weighted.reward,
        Example.RockPaperScissors.reward,
        apply_ite Rat.cast
      ]

/-- The rational tree of weighted rock-paper-scissors, cast, is the library's. -/
theorem
  game_weighted
  :
    (tree weighted).game = Example.RockPaperScissors.Weighted.reward.extensive.game
  :=
    by
    rw [
      game_tree,
      cast_weighted
    ]

/-- What `lake exe rps` computes is the library's CFR [Zinkevich et al. 2007] on weighted rock-paper-scissors: the
rational memory after any number of epochs, cast to the reals, is `Normal.Reward.extensive`'s `cfrVanilla`, in regret
and in weight, at every throw of both turns. -/
theorem
  cast_cfrVanilla
    (epochs : ℕ)
    (turn   : Normal.Turn (Fin 3) (Fin 3))
    (edge   : Menu turn)
  :
    (((cfrVanilla rules (tree weighted) epochs).regret.get turn edge.1 : ℚ) : ℝ) =
    (Example.RockPaperScissors.Weighted.reward.extensive.cfrVanilla epochs).regret turn edge ∧
    (((cfrVanilla rules (tree weighted) epochs).weight.get turn edge.1 : ℚ) : ℝ) =
    (Example.RockPaperScissors.Weighted.reward.extensive.cfrVanilla epochs).weight turn edge
  :=
    ⟨(casts_cfrVanilla (lawful _) game_weighted epochs).regret turn edge,
     (casts_cfrVanilla (lawful _) game_weighted epochs).weight turn edge⟩

/-- The average strategy `lake exe rps` reports on is the library's average strategy. -/
theorem
  cast_averageStrategy
    (epochs : ℕ)
    (turn   : Normal.Turn (Fin 3) (Fin 3))
    (edge   : Menu turn)
  :
    ((((cfrVanilla rules (tree weighted) epochs).averageStrategy rules).get turn edge.1 : ℚ) : ℝ) =
    ((Example.RockPaperScissors.Weighted.reward.extensive.cfrVanilla epochs).averageStrategy turn).density edge
  :=
    casts_averageStrategy_cfrVanilla (lawful _) game_weighted epochs turn edge

/-- The value `lake exe rps` prints is the game's value under the library's average strategy. -/
theorem
  cast_value
    (epochs : ℕ)
    (player : Normal.Turn (Fin 3) (Fin 3))
  :
    (((tree weighted).value rules
      ((cfrVanilla rules (tree weighted) epochs).averageStrategy rules).get player : ℚ) : ℝ) =
    Example.RockPaperScissors.Weighted.reward.extensive.game.value
      (Example.RockPaperScissors.Weighted.reward.extensive.cfrVanilla epochs).averageStrategy
      player
  :=
    cast_value_averageStrategy (lawful _) game_weighted epochs player

end Compute.RockPaperScissors
