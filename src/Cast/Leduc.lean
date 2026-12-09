import Mccfr.Compute.Solve
import Mccfr.Example.Leduc.Recall
import Compute.Leduc
namespace Compute.Leduc

/-- The rational rules list each infoset's past as the library's. -/
theorem
  past_eq
    (spot : Example.Leduc.Spot)
  :
    rules.past spot = (Example.Leduc.past spot).map fun choice => (choice.1, choice.2.1)
  :=
    by
    obtain ⟨player, bets, rank, _ | ⟨_ | ⟨_ | _, _ | _⟩, board⟩⟩ := spot
    · simp [
        rules,
        within,
        opening,
        Example.Leduc.past,
        Example.Leduc.within,
        Example.Leduc.opening,
        Example.Leduc.act_val,
        Example.Leduc.Legal,
        apply_ite (List.map _)
      ]
    · simp [
        rules,
        within,
        opening,
        Example.Leduc.past,
        Example.Leduc.within,
        Example.Leduc.opening,
        Example.Leduc.act_val,
        Example.Leduc.Legal,
        apply_ite (List.map _)
      ]
    · simp [
        rules,
        within,
        opening,
        Example.Leduc.past,
        Example.Leduc.within,
        Example.Leduc.opening,
        Example.Leduc.act_val,
        Example.Leduc.Legal,
        apply_ite (List.map _)
      ]
    · simp [
        rules,
        within,
        opening,
        Example.Leduc.past,
        Example.Leduc.within,
        Example.Leduc.opening,
        Example.Leduc.act_val,
        Example.Leduc.Legal,
        apply_ite (List.map _)
      ]
    · simp [
        rules,
        within,
        opening,
        Example.Leduc.past,
        Example.Leduc.within,
        Example.Leduc.opening,
        Example.Leduc.act_val,
        Example.Leduc.Legal,
        apply_ite (List.map _)
      ]
    · simp [
        rules,
        within,
        opening,
        Example.Leduc.past,
        Example.Leduc.within,
        Example.Leduc.opening,
        Example.Leduc.act_val,
        Example.Leduc.Legal,
        apply_ite (List.map _)
      ]

/-- The actions a round allows, listed, sum as the library's. -/
theorem
  sum_legal
    (term : Fin 3 → ℝ)
  :
    ∀ bets : Fin 3, (([0, 1, 2].filter fun action => decide (Example.Leduc.Legal bets action)).map term).sum =
    ∑ action ∈ Example.Leduc.legal bets, term action
  :=
    by
    simp [
      Fin.forall_fin_succ,
      Example.Leduc.legal,
      Example.Leduc.Legal,
      Finset.sum_filter,
      Fin.sum_univ_three,
      add_assoc
    ]

/-- The rational rules list each menu as the library's. -/
theorem
  menu_eq
    (spot : Example.Leduc.Spot)
    (term : Example.Leduc.Edge → ℝ)
  :
    ((rules.menu spot).map term).sum = ∑ edge : Menu spot, term edge.1
  :=
    by
    rw [Example.Leduc.sum_menu]
    simpa [rules, Function.comp_def] using sum_legal (fun action => term (.inr action)) spot.bets

/-- The rational rules of Leduc hold'em list the library's Leduc hold'em. -/
theorem
  lawful
  :
    rules.Lawful Example.Leduc.past
  where
    infos  := fun spot =>
      List.mem_flatMap.mpr ⟨spot.player, (by decide : ∀ player : Fin 2, player ∈ [0, 1]) _,
        List.mem_flatMap.mpr ⟨spot.bets, (by decide : ∀ bets : Fin 3, bets ∈ [0, 1, 2]) _,
          List.mem_flatMap.mpr ⟨spot.rank, (by decide : ∀ rank : Fin 3, rank ∈ [0, 1, 2]) _,
            List.mem_map.mpr ⟨spot.board, (by decide : ∀ board, board ∈ boards) _, rfl⟩⟩⟩⟩
    edges  := fun term => by
      simp [
        rules,
        cards,
        Fintype.sum_sum_type,
        Fintype.sum_prod_type,
        Fin.sum_univ_three
      ]
      ring
    menus  := menu_eq
    player := fun _ => rfl
    past   := past_eq

/-- The first card's odds are odds already. -/
theorem
  current_first
  :
    Regret.current (fun edge => (first edge : ℝ)) = Example.Leduc.first
  :=
    (congrArg Regret.current (funext (Sum.rec (fun _ => by simp [first, Example.Leduc.first])
      fun _ => by simp [first, Example.Leduc.first]))).trans (Regret.current_density _)

/-- The odds of a later card are odds already: five cards are left after one hole card, four after two. -/
theorem
  current_deal
    (mine : Example.Leduc.Card)
    (hers : Example.Leduc.Card)
  :
    Regret.current (fun edge => (deal mine hers edge : ℝ)) = Example.Leduc.deal mine hers
  :=
    by
    have left : ∀ mine hers : Example.Leduc.Card,
        (Finset.univ.filter fun left : Example.Leduc.Card => left ≠ mine ∧ left ≠ hers).card =
        if mine = hers then 5 else 4 :=
      by decide
    refine (congrArg Regret.current (funext (Sum.rec (fun card => ?_) fun _ => ?_))).trans (Regret.current_density _)
    · simp [deal, Example.Leduc.deal, left, apply_ite Rat.cast, apply_ite Nat.cast]
    · simp [deal, Example.Leduc.deal]

/-- A rational payment between the players, cast, is the library's. -/
theorem
  cast_paid
    (amount : ℚ)
  :
    (fun player => (paid amount player : ℝ)) = Game.paid 0 (amount : ℝ)
  :=
    funext fun player => by simp [paid, Game.paid, apply_ite Rat.cast]

/-- A tree's game under a choice between card and action edges is the choice between their games. -/
theorem
  game_elim
    {dealt : Example.Leduc.Card → Tree Example.Leduc.Spot Example.Leduc.Edge (Fin 2)}
    {acted : Fin 3 → Tree Example.Leduc.Spot Example.Leduc.Edge (Fin 2)}
    (edge  : Example.Leduc.Edge)
  :
    (Sum.elim dealt acted edge).game = Sum.elim (fun card => (dealt card).game) (fun bets => (acted bets).game) edge
  :=
    by
    obtain _ | _ := edge
    · rfl
    · rfl

/-- A rational betting round, cast, is the library's, when what follows its closes is. -/
theorem
  game_round
    (mine   : Fin 3)
    (hers   : Fin 3)
    (board  : Option (Option (Bool × Bool) × Fin 3))
    (stake  : ℕ)
    (size   : ℕ)
    (closed : ℕ → Option (Bool × Bool) → Tree Example.Leduc.Spot Example.Leduc.Edge (Fin 2))
  :
    (round mine hers board stake size closed).game =
    Example.Leduc.round mine hers board stake size fun total line => (closed total line).game
  :=
    by
    simp [
      round,
      branch,
      cast_paid,
      Tree.game,
      Example.Leduc.round,
      Example.Leduc.branch,
      apply_ite Tree.game
    ]

/-- The rational tree of Leduc hold'em, cast, is the library's Leduc hold'em. -/
theorem
  game_tree
  :
    tree.game = Example.Leduc.extensive.game
  :=
    by
    simp [
      tree,
      hand,
      river,
      game_round,
      showdown,
      cast_paid,
      Tree.game,
      game_elim,
      current_first,
      current_deal,
      Example.Leduc.extensive,
      Example.Leduc.game,
      Example.Leduc.hand,
      Example.Leduc.river,
      Example.Leduc.showdown,
      apply_ite Tree.game,
      apply_ite Rat.cast
    ]

/-- What `lake exe leduc` computes is the library's CFR [Zinkevich et al. 2007] on Leduc hold'em
[Southey et al. 2005]: the rational memory after any number of epochs, cast to the reals, is
`Example.Leduc.extensive.solve`, in regret and in weight, at every action of every infoset. -/
theorem
  cast_solve
    (epochs : ℕ)
    (spot   : Example.Leduc.Spot)
    (edge   : Menu spot)
  :
    (((solve rules tree epochs).regret.get spot edge.1 : ℚ) : ℝ) =
    (Example.Leduc.extensive.solve epochs).regret spot edge ∧
    (((solve rules tree epochs).weight.get spot edge.1 : ℚ) : ℝ) =
    (Example.Leduc.extensive.solve epochs).weight spot edge
  :=
    ⟨(casts_solve lawful game_tree epochs).regret spot edge, (casts_solve lawful game_tree epochs).weight spot edge⟩

/-- The average strategy `lake exe leduc` reports on is the library's average strategy. -/
theorem
  cast_average
    (epochs : ℕ)
    (spot   : Example.Leduc.Spot)
    (edge   : Menu spot)
  :
    ((((solve rules tree epochs).average rules).get spot edge.1 : ℚ) : ℝ) =
    ((Example.Leduc.extensive.solve epochs).average spot).density edge
  :=
    casts_average_solve lawful game_tree epochs spot edge

/-- The value `lake exe leduc` prints is Leduc hold'em's value under the library's average strategy. -/
theorem
  cast_value
    (epochs : ℕ)
    (player : Fin 2)
  :
    ((tree.value rules ((solve rules tree epochs).average rules).get player : ℚ) : ℝ) =
    Example.Leduc.extensive.game.value (Example.Leduc.extensive.solve epochs).average player
  :=
    cast_value_average lawful game_tree epochs player

end Compute.Leduc
