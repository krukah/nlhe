import Nlhe.Least
import Nlhe.Table.Conservation
import Nlhe.Cfr.Exact

/-! Every hand ends. Each legal action lowers a six-part rank, compared left to right:

1. streets left to deal — a deal;
2. chips behind — any action that commits a chip;
3. seats still betting — a fold, or an all-in for nothing;
4. seats in the one state a chipless action can still leave — the same, from a seat not betting;
5. ticks until the street has gone around — a check;
6. ticks until the action reaches a seat that owes chips — a check after that.

Nothing is assumed about how the state was reached. -/

namespace Nlhe
namespace Game

variable
  {n : Nat}

/-- A per-seat quantity, summed over the table. -/
def
  tally
    (g : Game n)
    (φ : Seat → Nat)
  :
    Nat
  :=
    (g.seats.toList.map φ).sum

/-- Seats in a given state. -/
def
  census
    (g     : Game n)
    (state : State)
  :
    Nat
  :=
    g.tally fun s => if s.state = state then 1 else 0

def
  streetsLeft
    (g : Game n)
  :
    Nat
  :=
    3 - g.street.toNat

/-- Seats in the state a chipless action can still leave: folded while a blind is owed, all-in
after. -/
def
  posture
    (g : Game n)
  :
    Nat
  :=
    if g.mustPost then g.census .folding else g.census .shoving

/-- The seat the action reaches at tick `t`. -/
def
  seatAt
    (g : Game n)
    (t : Nat)
  :
    Seat
  :=
    g.seat ⟨(g.dealer.val + t) % n, Nat.mod_lt _ g.dealer.pos⟩

/-- The seat at tick `t` is betting and owes chips. -/
def
  OwesAt
    (g : Game n)
    (t : Nat)
  :
    Prop
  :=
    (g.seatAt t).state = .betting ∧ (g.seatAt t).stake ≠ g.maxStake

/-- Ticks until the action reaches a seat that owes chips. -/
noncomputable def
  gap
    (g : Game n)
  :
    Nat
  :=
    least fun k => g.OwesAt (g.ticker + k)

noncomputable def
  rank
    (g : Game n)
  :
    Nat × Nat × Nat × Nat × Nat × Nat
  :=
    (g.streetsLeft, g.behind, g.census .betting, g.posture, n + 3 - g.ticker, g.gap)

@[instance_reducible]
def
  order
  :
    WellFoundedRelation (Nat × Nat × Nat × Nat × Nat × Nat)
  :=
    Prod.lex Nat.lt_wfRel
      (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel (Prod.lex Nat.lt_wfRel Nat.lt_wfRel))))

/-- `g'` ranks strictly below `g`. -/
def
  Before
    (g' : Game n)
    (g  : Game n)
  :
    Prop
  :=
    order.rel g'.rank g.rank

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

theorem
  setActor_tally
    (g : Game n)
    (f : Seat → Seat)
    (φ : Seat → Nat)
  :
    (g.setActor f).tally φ + φ g.actor = g.tally φ + φ (f g.actor)
  :=
    by
    have := sum_set (g.seats.toList.map φ) g.actorIdx.val (by simp) (φ (f g.actor))
    simpa [
      setActor,
      tally,
      actor,
      seat,
      Vector.toList_set,
      List.map_set
    ] using this

/-- Rewriting the actor to itself changes nothing. -/
theorem
  setActor_id
    (g    : Game n)
    (f    : Seat → Seat)
    (same : f g.actor = g.actor)
  :
    g.setActor f = g
  :=
    by
    unfold setActor
    rw [same]
    change ({ g with seats := g.seats.set g.actorIdx.val (g.seats[g.actorIdx.val]'g.actorIdx.isLt) g.actorIdx.isLt } :
        Game n) = g
    rw [Vector.set_getElem_self]

theorem
  seek_board
    (fuel : Nat)
    (g    : Game n)
  :
    (seek fuel g).board = g.board
  :=
    by
    induction fuel generalizing g with
    | zero => rfl
    | succ fuel ih =>
      simp only [seek]
      split <;> simp [ih]

theorem
  seek_dealer
    (fuel : Nat)
    (g    : Game n)
  :
    (seek fuel g).dealer = g.dealer
  :=
    by
    induction fuel generalizing g with
    | zero => rfl
    | succ fuel ih =>
      simp only [seek]
      split <;> simp [ih]

theorem
  nextPlayer_seats
    (g : Game n)
  :
    g.nextPlayer.seats = g.seats
  :=
    by
    unfold nextPlayer
    split <;> simp [seek_seats]

theorem
  nextPlayer_pot
    (g : Game n)
  :
    g.nextPlayer.pot = g.pot
  :=
    by
    unfold nextPlayer
    split <;> simp [seek_pot]

theorem
  nextPlayer_board
    (g : Game n)
  :
    g.nextPlayer.board = g.board
  :=
    by
    unfold nextPlayer
    split <;> simp [seek_board]

theorem
  nextPlayer_dealer
    (g : Game n)
  :
    g.nextPlayer.dealer = g.dealer
  :=
    by
    unfold nextPlayer
    split <;> simp [seek_dealer]

/-- The ticker moves forward, and past no betting seat. -/
theorem
  seek_spec
  :
    ∀ (fuel : Nat) (g : Game n),
      ∃ t, 0 < t ∧ (seek (fuel + 1) g).ticker = g.ticker + t
        ∧ ∀ i, 0 < i → i < t → (g.seatAt (g.ticker + i)).state ≠ .betting
  | 0, g => by
    refine ⟨1, Nat.one_pos, ?_, fun i lo hi => absurd hi (by omega)⟩
    rw [seek]
    split <;> rfl
  | fuel + 1, g => by
    rw [seek]
    split
    · exact ⟨1, Nat.one_pos, rfl, fun i lo hi => absurd hi (by omega)⟩
    · next idle =>
      obtain ⟨t, pos, tick, clear⟩ := seek_spec fuel { g with ticker := g.ticker + 1 }
      refine ⟨t + 1, by omega, by
        rw [tick]
        change g.ticker + 1 + t = _
        omega, fun i lo hi => ?_⟩
      by_cases one : i = 1
      · subst one
        exact idle
      · have := clear (i - 1) (by omega) (by omega)
        have step : g.ticker + 1 + (i - 1) = g.ticker + i := by omega
        rw [show ({ g with ticker := g.ticker + 1 } : Game n).ticker = g.ticker + 1 from rfl, step] at this
        exact this

/-- The round is open at a choice. -/
theorem
  not_alright
    {g      : Game n}
    (choice : g.isChoice = true)
  :
    g.isEveryoneAlright = false
  :=
    by
    cases alright : g.isEveryoneAlright with
    | false => rfl
    | true =>
      simp only [isChoice, mustStop, mustDeal, alright] at choice
      split at choice <;> simp_all

/-- An unmatched table has a seat that owes, and the action reaches it. -/
theorem
  exists_owes
    (g         : Game n)
    (unmatched : g.isEveryoneMatched = false)
  :
    ∃ k, g.OwesAt (g.ticker + k)
  :=
    by
    simp only [isEveryoneMatched, List.all_eq_false, List.mem_filter] at unmatched
    obtain ⟨s, ⟨mem, betting⟩, owes⟩ := unmatched
    obtain ⟨i, lt, eq⟩ := List.mem_iff_getElem.mp mem
    have lt' : i < n := by simpa using lt
    obtain ⟨k, hk⟩ := reach n (g.dealer.val + g.ticker) i lt'
    have idx : (g.dealer.val + (g.ticker + k)) % n = i := by
      rw [← Nat.add_assoc]
      exact hk
    have here : g.seatAt (g.ticker + k) = s := by
      simp only [seatAt, seat, idx]
      simpa using eq
    exact ⟨k, by
      rw [OwesAt, here]
      exact ⟨by simpa using betting, by simpa using owes⟩⟩

/-- Passing the action from a seat that owes nothing, with nothing else changed. -/
theorem
  idle_before
    (g       : Game n)
    (live    : g.isEveryoneAlright = false)
    (settled : ¬g.OwesAt g.ticker)
  :
    Before g.nextPlayer g
  :=
    by
    have pos := g.dealer.pos
    obtain ⟨hs, hb, hc, hp⟩ := frame (nextPlayer_seats g) (nextPlayer_pot g) (nextPlayer_board g)
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨t, tpos, tick, clear⟩ := seek_spec m g
    have next : g.nextPlayer = seek (m + 1) g := by simp [nextPlayer, live]
    rw [← next] at tick
    by_cases early : g.ticker ≤ m + 1 + 2
    · exact before_ticker hs hb (hc _) hp (by omega)
    · have touched : g.isEveryoneTouched = true := by
        simp only [isEveryoneTouched, decide_eq_true_eq]
        split <;> (try split) <;> omega
      have unmatched : g.isEveryoneMatched = false := by
        cases matched : g.isEveryoneMatched with
        | false => rfl
        | true => simp [isEveryoneAlright, isEveryoneCalling, touched, matched] at live
      have ex := exists_owes g unmatched
      have spec : g.OwesAt (g.ticker + g.gap) := least_spec ex
      have nonzero : g.gap ≠ 0 := fun zero =>
        settled (by
          have here : g.ticker + g.gap = g.ticker := by omega
          rw [here] at spec
          exact spec)
      have le : t ≤ g.gap := Nat.le_of_not_lt fun lt => clear g.gap (Nat.pos_of_ne_zero nonzero) lt spec.1
      have moved : g.nextPlayer.OwesAt (g.nextPlayer.ticker + (g.gap - t)) := by
        rw [owesAt_congr (nextPlayer_seats g) (nextPlayer_dealer g), tick]
        have : g.ticker + t + (g.gap - t) = g.ticker + g.gap := by omega
        rw [this]
        exact spec
      exact before_gap hs hb (hc _) hp (by omega) (Nat.lt_of_le_of_lt (least_le moved) (by omega))

/-- Committing a chip lowers the chips behind. -/
theorem
  bet_before
    (g      : Game n)
    (chips  : Chips)
    (afford : chips ≤ g.actor.stack)
    (pos    : 0 < chips)
  :
    Before (g.bet chips).nextPlayer g
  :=
    by
    obtain ⟨hs, hb, -, -⟩ := frame (nextPlayer_seats (g.bet chips)) (nextPlayer_pot _) (nextPlayer_board _)
    have total := bet_total g chips afford
    have pot : (g.bet chips).pot = g.pot + chips := by
      unfold bet allIn
      split <;> rfl
    have street : (g.bet chips).streetsLeft = g.streetsLeft := by
      unfold bet allIn
      split <;> rfl
    refine before_behind (hs.trans street) ?_
    rw [hb]
    unfold Game.total at total
    rw [pot] at total
    chips

/-- Folding or going all-in for nothing: one seat's state moves, and never back to betting. -/
theorem
  restate_before
    (g           : Game n)
    (state       : State)
    (third       : State)
    (live        : g.isEveryoneAlright = false)
    (h₁          : state ≠ .betting)
    (h₂          : third ≠ .betting)
    (h₃          : third ≠ state)
    (post        : ∀ g' : Game n, g'.pot = g.pot → g'.board = g.board → g'.posture = g'.census third)
  :
    Before (g.setActor (·.withState state)).nextPlayer g
  :=
    by
    by_cases same : g.actor.state = state
    · have fixed : g.actor.withState state = g.actor := by
        rw [← same]
        rfl
      rw [setActor_id g _ fixed]
      exact idle_before g live fun owes => h₁ (same.symm.trans owes.1)
    · obtain ⟨hs, hb, hc, hp⟩ :=
        frame (nextPlayer_seats (g.setActor (·.withState state))) (nextPlayer_pot _) (nextPlayer_board _)
      have behind : (g.setActor (·.withState state)).behind = g.behind := by
        have := setActor_state_total g state
        simp only [total, setActor_pot] at this
        chips
      have betting :
          (g.setActor (·.withState state)).census .betting + (if g.actor.state = .betting then 1 else 0)
            = g.census .betting + (if state = .betting then 1 else 0) :=
        setActor_tally g (·.withState state) fun s => if s.state = .betting then 1 else 0
      have other :
          (g.setActor (·.withState state)).census third + (if g.actor.state = third then 1 else 0)
            = g.census third + (if state = third then 1 else 0) :=
        setActor_tally g (·.withState state) fun s => if s.state = third then 1 else 0
      by_cases bets : g.actor.state = .betting
      · refine before_census hs (hb.trans behind) ?_
        rw [hc]
        simp only [bets, h₁, ↓reduceIte] at betting
        exact (by omega : (g.setActor (·.withState state)).census .betting < g.census .betting)
      · have isThird : g.actor.state = third := by
          cases actor : g.actor.state <;> cases state <;> cases third <;> simp_all
        refine before_posture hs (hb.trans behind) ?_ ?_
        · rw [hc]
          simp only [bets, h₁, ↓reduceIte] at betting
          exact (by omega : (g.setActor (·.withState state)).census .betting = g.census .betting)
        · rw [hp, post (g.setActor (·.withState state)) rfl rfl, post g rfl rfl]
          simp only [isThird, h₃.symm, ↓reduceIte] at other
          exact (by omega : (g.setActor (·.withState state)).census third < g.census third)

theorem
  toRaise_pos
    (g : Game n)
  :
    0 < g.toRaise
  :=
    by
    unfold toRaise
    dsimp only
    have := Nat.le_max_right
      (((g.live.map Seat.stake).foldl podium (0, 0)).1 - ((g.live.map Seat.stake).foldl podium (0, 0)).2) bigBlind
    unfold bigBlind at this ⊢
    chips


private theorem
  contains_foldl
    (seats : List Seat)
    (init  : Hand)
    (c     : Card)
    (held  : init.contains c = true)
  :
    (seats.foldl (fun h s => h.union s.cards.toHand) init).contains c = true
  :=
    by
    induction seats generalizing init with
    | nil => exact held
    | cons s rest ih => exact ih _ (by simp [held])

/-- Cards dealt from the deck are not on the board. -/
theorem
  overlaps_board
    {g     : Game n}
    {cards : Hand}
    (sub   : cards.subset g.deck.toHand = true)
  :
    g.board.toHand.overlaps cards = false
  :=
    by
    rw [Hand.subset_iff] at sub
    cases h : g.board.toHand.overlaps cards
    · rfl
    · obtain ⟨c, onBoard, dealt⟩ := Finset.not_disjoint_iff.mp ((Hand.overlaps_iff _ _).mp h)
      have := sub dealt
      rw [Hand.mem_toFinset] at onBoard
      rw [
        deck,
        Deck.toHand_ofHand,
        Hand.mem_toFinset,
        Hand.contains_complement,
        contains_foldl _ _ c onBoard
      ] at this
      exact absurd this (by decide)

/-- Every legal action lowers the rank. -/
theorem
  act_before
    {g     : Game n}
    {a     : Action}
    (legal : g.Legal a)
  :
    Before (g.act a) g
  :=
    by
    have afford := legal.afford
    cases a with
    | check =>
      simp only [
        Legal,
        isAllowed,
        mayCheck,
        Bool.and_eq_true,
        beq_iff_eq
      ] at legal
      exact idle_before g (not_alright legal.1.1) fun owes => owes.2 legal.2.2.symm
    | fold =>
      simp only [Legal, isAllowed, Bool.and_eq_true, Bool.not_eq_true'] at legal
      refine restate_before g .folding .shoving (not_alright legal.1.1) (by decide) (by decide) (by decide) ?_
      intro g' pot board
      have : g'.mustPost = false := by
        rw [← legal.1.2]
        simp [mustPost, street, pot, board]
      simp [posture, this]
    | call chips =>
      simp only [
        Legal,
        isAllowed,
        mayCall,
        mayFold,
        Bool.and_eq_true,
        beq_iff_eq,
        decide_eq_true_eq
      ] at legal
      exact bet_before g chips afford (by
        have := legal.1.2.1.2
        have := legal.2
        chips)
    | shove chips =>
      simp only [
        Legal,
        isAllowed,
        mayShove,
        Bool.and_eq_true,
        beq_iff_eq,
        decide_eq_true_eq
      ] at legal
      exact bet_before g chips afford (by
        have := legal.1.2.2
        have := legal.2
        chips)
    | raise chips =>
      simp only [Legal, isAllowed, Bool.and_eq_true, decide_eq_true_eq] at legal
      exact bet_before g chips afford (by
        have := legal.1.2
        have := toRaise_pos g
        chips)
    | blind chips =>
      simp only [Legal, isAllowed, Bool.and_eq_true, beq_iff_eq] at legal
      obtain ⟨⟨choice, owed⟩, rfl⟩ := legal
      by_cases zero : g.toPost = 0
      · have broke : g.actor.stack = 0 := by
          simp only [toPost, smallBlind, bigBlind] at zero
          by_cases small : g.pot < 1 <;> simp only [small, ↓reduceIte] at zero <;> chips
        have shoves : g.bet 0 = g.setActor (·.withState .shoving) := by
          have fixed : g.actor.bet 0 = g.actor := rfl
          unfold bet
          rw [setActor_id g _ fixed]
          change g.allIn = _
          unfold allIn
          simp only [broke, ↓reduceIte]
        change Before (g.bet g.toPost).nextPlayer g
        rw [zero, shoves]
        refine restate_before g .shoving .folding (not_alright choice) (by decide) (by decide) (by decide) ?_
        intro g' pot board
        have : g'.mustPost = true := by
          rw [← owed]
          simp [mustPost, street, pot, board]
        simp [posture, this]
      · exact bet_before g g.toPost afford (Nat.pos_of_ne_zero zero)
    | draw cards =>
      simp only [Legal, isAllowed, Bool.and_eq_true] at legal
      obtain ⟨board, dealt, next⟩ := Board.advance?_some legal.2 (overlaps_board legal.1.2)
      have run : g.act (.draw cards) = (g.reveal' board).nextPlayer.nextStreet := by simp only [act, dealt]
      rw [run]
      apply before_street
      change 3 - (g.reveal' board).nextPlayer.board.street.toNat < 3 - g.board.street.toNat
      rw [nextPlayer_board]
      have := Street.toNat_next next
      have := Street.toNat_le board.street
      change 3 - board.street.toNat < 3 - g.board.street.toNat
      omega

/-- No-Limit Hold'em terminates: from any state, every line of legal play is finite. -/
instance
  terminating
  (n : Nat)
  :
    Terminating (Game n)
  where
    wf :=
      Subrelation.wf (r := InvImage order.rel rank)
        (fun {_ _} ⟨m, eq⟩ => eq ▸ act_before m.property)
        (InvImage.wf rank order.wf)

/-- The full game tree below any state: every legal action, every deal, to every showdown. -/
def
  tree
    (g : Game n)
  :
    Tree g
  :=
    Tree.full g

end Game
end Nlhe
