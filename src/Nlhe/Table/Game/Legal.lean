import Nlhe.Table.Game.Options

namespace Nlhe

namespace Game

variable
  {n : Nat}

/-- Whether an action is legal here. A raise is bounded by the minimum raise and the stack, a
deal by the deck and the street; every other action must be the canonical one. -/
def
  isAllowed
    (g : Game n)
  :
    Action → Bool
  | .raise chips => g.mayRaise && decide (g.toRaise ≤ chips) && decide (chips < g.toShove)
  | .draw cards =>
    g.mustDeal && !g.mustStop && cards.subset g.deck.toHand
      && (g.street.next?.any fun s => cards.size == s.nRevealed)
  | .blind chips => g.isChoice && g.mustPost && chips == g.toPost
  | .shove chips => g.isChoice && !g.mustPost && g.mayShove && chips == g.toShove
  | .call chips => g.isChoice && !g.mustPost && g.mayCall && chips == g.toCall
  | .fold => g.isChoice && !g.mustPost && g.mayFold
  | .check => g.isChoice && !g.mustPost && g.mayCheck

/-- Legality as a proposition, so a move can carry its own proof. -/
def
  Legal
    (g : Game n)
    (a : Action)
  :
    Prop
  :=
    g.isAllowed a = true

instance
  (g : Game n)
  (a : Action)
  :
    Decidable (g.Legal a)
  :=
    by
      unfold Legal
      infer_instance

/-! ### Legality of each action -/

theorem
  legal_check_iff
    {g     : Game n}
  :
    g.Legal .check ↔
      g.isChoice = true ∧
      g.mustPost = false ∧
      g.mayCheck = true
  :=
    by
    simp [Legal, isAllowed, and_assoc]

theorem
  legal_fold_iff
    {g     : Game n}
  :
    g.Legal .fold ↔
      g.isChoice = true ∧
      g.mustPost = false ∧
      g.mayFold = true
  :=
    by
    simp [Legal, isAllowed, and_assoc]

theorem
  legal_call_iff
    {g     : Game n}
    {chips : Chips}
  :
    g.Legal (.call chips) ↔
      g.isChoice = true ∧
      g.mustPost = false ∧
      g.mayCall = true ∧
      chips = g.toCall
  :=
    by
    simp [Legal, isAllowed, and_assoc]

theorem
  legal_shove_iff
    {g     : Game n}
    {chips : Chips}
  :
    g.Legal (.shove chips) ↔
      g.isChoice = true ∧
      g.mustPost = false ∧
      g.mayShove = true ∧
      chips = g.toShove
  :=
    by
    simp [Legal, isAllowed, and_assoc]

theorem
  legal_blind_iff
    {g     : Game n}
    {chips : Chips}
  :
    g.Legal (.blind chips) ↔
      g.isChoice = true ∧
      g.mustPost = true ∧
      chips = g.toPost
  :=
    by
    simp [Legal, isAllowed, and_assoc]

theorem
  legal_raise_iff
    {g     : Game n}
    {chips : Chips}
  :
    g.Legal (.raise chips) ↔
      g.mayRaise = true ∧
      g.toRaise ≤ chips ∧
      chips < g.toShove
  :=
    by
    simp [Legal, isAllowed, and_assoc]

theorem
  legal_draw_iff
    {g     : Game n}
    {cards : Hand}
  :
    g.Legal (.draw cards) ↔
      g.mustDeal = true ∧
      g.mustStop = false ∧
      cards.subset g.deck.toHand = true ∧
      (g.street.next?.any fun s => cards.size == s.nRevealed) = true
  :=
    by
    simp only [
      Legal,
      isAllowed,
      Bool.and_eq_true,
      Bool.not_eq_true',
      and_assoc
    ]

end Game
end Nlhe
