import Nlhe.Least
import Nlhe.Table.Conservation
import Nlhe.Cfr.Exact
import Nlhe.Table.Termination.Measure

namespace Nlhe

namespace Game

variable
  {n : Nat}

section Order

variable
  {g' : Game n}
  {g : Game n}

theorem
  before_street
    (h : g'.streetsLeft < g.streetsLeft)
  :
    Before g' g
  :=
    Prod.Lex.left _ _ h

theorem
  before_behind
    (e₁ : g'.streetsLeft = g.streetsLeft)
    (h  : g'.behind < g.behind)
  :
    Before g' g
  :=
    by
    unfold Before rank
    rw [e₁]
    exact .right _ (.left _ _ h)

theorem
  before_census
    (e₁ : g'.streetsLeft = g.streetsLeft)
    (e₂ : g'.behind = g.behind)
    (h  : g'.census .betting < g.census .betting)
  :
    Before g' g
  :=
    by
    unfold Before rank
    rw [e₁, e₂]
    exact .right _ (.right _ (.left _ _ h))

theorem
  before_posture
    (e₁ : g'.streetsLeft = g.streetsLeft)
    (e₂ : g'.behind = g.behind)
    (e₃ : g'.census .betting = g.census .betting)
    (h  : g'.posture < g.posture)
  :
    Before g' g
  :=
    by
    unfold Before rank
    rw [e₁, e₂, e₃]
    exact .right _ (.right _ (.right _ (.left _ _ h)))

theorem
  before_ticker
    (e₁ : g'.streetsLeft = g.streetsLeft)
    (e₂ : g'.behind = g.behind)
    (e₃ : g'.census .betting = g.census .betting)
    (e₄ : g'.posture = g.posture)
    (h  : n + 3 - g'.ticker < n + 3 - g.ticker)
  :
    Before g' g
  :=
    by
    unfold Before rank
    rw [e₁, e₂, e₃, e₄]
    exact .right _ (.right _ (.right _ (.right _ (.left _ _ h))))

theorem
  before_gap
    (e₁ : g'.streetsLeft = g.streetsLeft)
    (e₂ : g'.behind = g.behind)
    (e₃ : g'.census .betting = g.census .betting)
    (e₄ : g'.posture = g.posture)
    (e₅ : n + 3 - g'.ticker = n + 3 - g.ticker)
    (h  : g'.gap < g.gap)
  :
    Before g' g
  :=
    by
    unfold Before rank
    rw [
      e₁,
      e₂,
      e₃,
      e₄,
      e₅
    ]
    exact .right _ (.right _ (.right _ (.right _ (.right _ h))))

/-- What the pot, the board and the seats determine. -/
theorem
  frame
    (seats : g'.seats = g.seats)
    (pot   : g'.pot = g.pot)
    (board : g'.board = g.board)
  :
    g'.streetsLeft = g.streetsLeft ∧ g'.behind = g.behind ∧ (∀ state, g'.census state = g.census state)
      ∧ g'.posture = g.posture
  :=
    by
    simp [
      streetsLeft,
      street,
      behind,
      census,
      tally,
      posture,
      mustPost,
      seats,
      pot,
      board
    ]

theorem
  owesAt_congr
    (seats  : g'.seats = g.seats)
    (dealer : g'.dealer = g.dealer)
    (t      : Nat)
  :
    g'.OwesAt t = g.OwesAt t
  :=
    by
    simp [
      OwesAt,
      seatAt,
      seat,
      maxStake,
      seats,
      dealer
    ]

end Order

end Game
end Nlhe
