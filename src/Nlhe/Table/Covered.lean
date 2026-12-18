import Nlhe.Table.Snap
import Nlhe.Table.Termination
import Nlhe.Table.Payout

/-!
# Every reachable hand is covered

`Showdown.run_sum` needs the largest contribution to belong to a hand still in. Legal play keeps
that true, together with three facts that carry it through a fold:

1. a seat's stake is part of what it spent;
2. a seat betting, or with chips in this street, put in at least as much on earlier streets as any
   other seat;
3. a folded seat has nothing in this street, or less than the top stake;
4. the seat to act is betting while the round is open.

A fold needs a stake below the top one, so the seat holding the top stake spent more than the
folder and is still in. A deal needs the round closed, so every betting seat matched the top stake
and the earlier-street order survives the reset.
-/

namespace Nlhe
namespace Game

variable
  {n : Nat}

/-! ### Seats under the transition's pieces -/

theorem
  seat_setActor
    (g : Game n)
    (f : Seat → Seat)
    (i : Fin n)
  :
    (g.setActor f).seat i = if i = g.actorIdx then f g.actor else g.seat i
  :=
    by
    simp only [seat, setActor, Vector.getElem_set]
    split <;> split <;> simp_all [Fin.ext_iff]

theorem
  actorIdx_setActor
    (g : Game n)
    (f : Seat → Seat)
  :
    (g.setActor f).actorIdx = g.actorIdx
  :=
    rfl

theorem
  actor_eq_seatAt
    (g : Game n)
  :
    g.actor = g.seatAt g.ticker
  :=
    rfl

theorem
  exists_maxStake
    (g : Game n)
  :
    ∃ i, (g.seat i).stake = g.maxStake
  :=
    by
    have pos := g.dealer.pos
    have attained : ∀ (l : List Nat) (a : Nat), l.foldl max a = a ∨ l.foldl max a ∈ l := by
      intro l
      induction l with
      | nil =>
        intro a
        exact .inl rfl
      | cons y l ih =>
        intro a
        rcases ih (max a y) with eq | mem
        · rw [List.foldl_cons, eq]
          rcases Nat.le_total a y with le | le
          · exact .inr (by
              rw [Nat.max_eq_right le]
              exact List.mem_cons_self)
          · exact .inl (Nat.max_eq_left le)
        · exact .inr (List.mem_cons_of_mem _ mem)
    rcases attained (g.seats.toList.map Seat.stake) 0 with zero | mem
    · refine ⟨g.dealer, Nat.le_antisymm ?_ (by
        unfold maxStake
        rw [zero]
        exact Nat.zero_le _)⟩
      have := g.seat_stake_le_maxStake g.dealer
      unfold maxStake at this ⊢
      rw [zero] at this ⊢
      exact this
    · obtain ⟨s, held, eq⟩ := List.mem_map.mp mem
      obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp held
      exact ⟨⟨i, by simpa using lt⟩, by simpa [seat, maxStake] using eq⟩

/-- Every residue is one to `n` steps ahead. -/
theorem
  reach_ahead
    (a   : Nat)
    (j   : Nat)
    (lt  : j < n)
  :
    ∃ k, 1 ≤ k ∧ k ≤ n ∧ (a + k) % n = j
  :=
    by
    obtain ⟨k, hk⟩ := reach n a j lt
    have pos : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) lt
    by_cases zero : k % n = 0
    · refine ⟨n, pos, Nat.le_refl _, ?_⟩
      rw [
        ← hk,
        Nat.add_mod a k,
        zero,
        Nat.add_zero,
        Nat.mod_mod,
        Nat.add_mod_right
      ]
    · refine ⟨k % n, Nat.pos_of_ne_zero zero, Nat.le_of_lt (Nat.mod_lt _ pos), ?_⟩
      rw [← hk, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- `seek` stops on a betting seat if one lies within its fuel. -/
theorem
  seek_betting
  :
    ∀ (fuel : Nat) (g : Game n) (k : Nat), 1 ≤ k → k ≤ fuel →
      (g.seatAt (g.ticker + k)).state = .betting → (seek fuel g).actor.state = .betting
  | 0, _, _, lo, hi, _ => absurd hi (by chips)
  | fuel + 1, g, k, lo, hi, bets => by
    rw [seek]
    split
    · assumption
    · rename_i idle
      by_cases one : k = 1
      · subst one
        exact absurd bets idle
      · refine seek_betting fuel _ (k - 1) (by chips) (by chips) ?_
        have : g.ticker + 1 + (k - 1) = g.ticker + k := by chips
        change (g.seatAt (g.ticker + 1 + (k - 1))).state = .betting
        rw [this]
        exact bets

/-- An open round has a betting seat, and `nextPlayer` hands it the action. -/
theorem
  nextPlayer_actor
    (g       : Game n)
    (betting : ∃ i, (g.seat i).state = .betting)
    (open_   : g.isEveryoneAlright = false)
  :
    g.nextPlayer.actor.state = .betting
  :=
    by
    obtain ⟨i, bets⟩ := betting
    obtain ⟨k, lo, hi, idx⟩ := reach_ahead (g.dealer.val + g.ticker) i.val i.isLt
    have at_i : g.seatAt (g.ticker + k) = g.seat i := by
      simp only [seatAt, seat]
      congr 2
      rw [← Nat.add_assoc, idx]
    simp only [nextPlayer, open_, Bool.false_eq_true, ↓reduceIte]
    exact seek_betting n g k lo hi (at_i ▸ bets)

theorem
  maxStake_congr
    {g'   : Game n}
    {g    : Game n}
    (same : ∀ i, (g'.seat i).stake = (g.seat i).stake)
  :
    g'.maxStake = g.maxStake
  :=
    by
    obtain ⟨i, hi⟩ := g.exists_maxStake
    obtain ⟨j, hj⟩ := g'.exists_maxStake
    refine Nat.le_antisymm ?_ ?_
    · rw [← hj, same]
      exact g.seat_stake_le_maxStake j
    · rw [← hi, ← same]
      exact g'.seat_stake_le_maxStake i

/-- A table with an open round has a betting seat. -/
theorem
  exists_betting
    (g     : Game n)
    (open_ : g.isEveryoneAlright = false)
  :
    ∃ i, (g.seat i).state = .betting
  :=
    by
    simp only [
      isEveryoneAlright,
      Bool.or_eq_false_iff,
      isEveryoneShoving,
      List.all_eq_false,
      live,
      List.mem_filter,
      bne_iff_ne,
      ne_eq,
      beq_iff_eq
    ] at open_
    obtain ⟨s, ⟨mem, live⟩, idle⟩ := open_.2
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp mem
    have lt' : i < n := by simpa using lt
    refine ⟨⟨i, lt'⟩, ?_⟩
    simp only [seat]
    simp only [Vector.getElem_toList] at live idle
    cases h : g.seats[i].state <;> simp_all

/-- Whatever came before, `nextPlayer` leaves a betting seat to act if the round is open. -/
theorem
  actor_nextPlayer
    (g     : Game n)
    (open_ : g.nextPlayer.isEveryoneAlright = false)
  :
    g.nextPlayer.actor.state = .betting
  :=
    by
    cases alright : g.isEveryoneAlright with
    | false => exact nextPlayer_actor g (exists_betting g alright) alright
    | true => simp [nextPlayer, alright] at open_

/-! ### The invariant -/

/-- What the seats of a hand in legal play satisfy. -/
structure
  Fair
    (g : Game n)
  :
    Prop
  where
    stake_le : ∀ i, (g.seat i).stake ≤ (g.seat i).spent
    prior_le : ∀ i j, ((g.seat j).state = .betting ∨ 0 < (g.seat j).stake) →
      (g.seat i).spent - (g.seat i).stake ≤ (g.seat j).spent - (g.seat j).stake
    folded   : ∀ i, (g.seat i).state = .folding → (g.seat i).stake = 0 ∨ (g.seat i).stake < g.maxStake
    covered  : ∃ l, (g.seat l).state ≠ .folding ∧ ∀ i, (g.seat i).spent ≤ (g.seat l).spent

theorem
  Fair.congr
    {g'   : Game n}
    {g    : Game n}
    (fair : g.Fair)
    (same : ∀ i, g'.seat i = g.seat i)
  :
    g'.Fair
  :=
    by
    have stakes := maxStake_congr fun i => congrArg Seat.stake (same i)
    exact ⟨fun i => same i ▸ fair.stake_le i, fun i j => same i ▸ same j ▸ fair.prior_le i j,
      fun i => same i ▸ stakes ▸ fair.folded i, let ⟨l, live, top⟩ := fair.covered; ⟨l, same l ▸ live,
        fun i => same i ▸ same l ▸ top i⟩⟩

theorem
  seat_nextPlayer
    (g : Game n)
    (i : Fin n)
  :
    g.nextPlayer.seat i = g.seat i
  :=
    by
    simp [seat, nextPlayer_seats]

/-- A hand in legal play: fair seats, and a betting seat to act while the round is open. -/
structure
  Sound
    (g : Game n)
  :
    Prop
  where
    fair  : g.Fair
    actor : g.isEveryoneAlright = false → g.actor.state = .betting

theorem
  Sound.nextPlayer
    {g    : Game n}
    (fair : g.Fair)
  :
    g.nextPlayer.Sound
  :=
    ⟨fair.congr (seat_nextPlayer g), actor_nextPlayer g⟩

theorem
  actor_eq_seat
    (g : Game n)
  :
    g.actor = g.seat g.actorIdx
  :=
    rfl

/-- A seat that owes chips spent less than the seat holding the top stake, which is still in. -/
theorem
  Fair.short
    {g    : Game n}
    (fair : g.Fair)
    (owes : g.actor.stake < g.maxStake)
  :
    ∃ m, (g.seat m).state ≠ .folding ∧ g.actor.spent < (g.seat m).spent
  :=
    by
    obtain ⟨m, top⟩ := g.exists_maxStake
    refine ⟨m, fun folds => ?_, ?_⟩
    · rcases fair.folded m folds with zero | less <;> chips
    · have prior := fair.prior_le g.actorIdx m (.inr (by chips))
      have mine : g.actor.stake ≤ g.actor.spent := fair.stake_le g.actorIdx
      have theirs := fair.stake_le m
      have gap : g.actor.spent - g.actor.stake + g.actor.stake = g.actor.spent := Nat.sub_add_cancel mine
      have gap' :
          (g.seat m).spent - (g.seat m).stake + (g.seat m).stake
            = (g.seat m).spent :=
        Nat.sub_add_cancel theirs
      rw [← actor_eq_seat] at prior
      chips

/-- Folding keeps the seats fair: the folder owes chips, so it never held the top total. -/
theorem
  Fair.fold
    {g    : Game n}
    (fair : g.Fair)
    (bets : g.actor.state = .betting)
    (owes : g.actor.stake < g.maxStake)
  :
    g.fold.Fair
  :=
    by
    have seat_fold :
        ∀ i, g.fold.seat i = if i = g.actorIdx then g.actor.withState .folding else g.seat i :=
      g.seat_setActor _
    have stakes : g.fold.maxStake = g.maxStake := maxStake_congr fun i => by
      rw [seat_fold]
      split
      · subst_vars
        rfl
      · rfl
    obtain ⟨m, live_m, short⟩ := fair.short owes
    obtain ⟨l, live, top⟩ := fair.covered
    have other : l ≠ g.actorIdx := fun eq => by
      have := top m
      rw [eq, ← actor_eq_seat] at this
      chips
    refine ⟨fun i => ?_, fun i j premise => ?_, fun i folds => ?_, ⟨l, ?_, fun i => ?_⟩⟩
    · rw [seat_fold]
      split
      · rw [actor_eq_seat]
        exact fair.stake_le _
      · exact fair.stake_le i
    · rw [seat_fold, seat_fold]
      rw [seat_fold] at premise
      split at premise
      · rename_i eq
        subst eq
        have := fair.prior_le i g.actorIdx (.inl bets)
        split <;> simp_all [Seat.withState, ← actor_eq_seat]
      · have := fair.prior_le i j premise
        split <;> simp_all [Seat.withState, ← actor_eq_seat]
    · rw [stakes]
      rw [seat_fold] at folds ⊢
      split
      · exact .inr owes
      · rename_i other
        simp only [other, ↓reduceIte] at folds
        exact fair.folded i folds
    · simp only [seat_fold, other, ↓reduceIte]
      exact live
    · simp only [seat_fold, other, ↓reduceIte]
      split
      · rw [actor_eq_seat]
        exact top _
      · exact top i

theorem
  seat_bet
    (g     : Game n)
    (chips : Chips)
    (i     : Fin n)
  :
    (g.bet chips).seat i =
      if i = g.actorIdx then
        (if (g.actor.bet chips).stack = 0 then (g.actor.bet chips).withState .shoving else g.actor.bet chips)
      else g.seat i
  :=
    by
    unfold bet allIn
    have first := g.seat_setActor (·.bet chips)
    have actor' : ((g.setActor (·.bet chips)).addPot chips).actor = g.actor.bet chips := by
      change (g.setActor (·.bet chips)).seat g.actorIdx = _
      simp only [first, ↓reduceIte]
    split
    · rename_i broke
      rw [seat_setActor, actor']
      change (if i = g.actorIdx then _ else (g.setActor (·.bet chips)).seat i) = _
      rw [first]
      rw [actor'] at broke
      split <;> simp_all
    · rename_i solvent
      change (g.setActor (·.bet chips)).seat i = _
      rw [first]
      rw [actor'] at solvent
      split <;> simp_all

/-- A bet keeps the seats fair: the bettor's earlier streets are untouched, and if it now holds
the top total it is still in. -/
theorem
  Fair.bet
    {g     : Game n}
    (fair  : g.Fair)
    (bets  : g.actor.state = .betting)
    (chips : Chips)
  :
    (g.bet chips).Fair
  :=
    by
    set b := if (g.actor.bet chips).stack = 0 then (g.actor.bet chips).withState .shoving else g.actor.bet chips
    have hb :
        b.stake = g.actor.stake + chips ∧ b.spent = g.actor.spent + chips ∧ b.state ≠ .folding := by
      simp only [b]
      split <;> simp [Seat.bet, Seat.withState, bets]
    have seat' : ∀ i, (g.bet chips).seat i = if i = g.actorIdx then b else g.seat i := g.seat_bet chips
    have grows : g.maxStake ≤ (g.bet chips).maxStake := by
      obtain ⟨m, top⟩ := g.exists_maxStake
      refine Nat.le_trans ?_ ((g.bet chips).seat_stake_le_maxStake m)
      rw [seat', ← top]
      split
      · rename_i eq
        subst eq
        rw [hb.1, ← actor_eq_seat]
        chips
      · exact Nat.le_refl _
    obtain ⟨l, live, top⟩ := fair.covered
    have actorStake := fair.stake_le g.actorIdx
    rw [← actor_eq_seat] at actorStake
    refine ⟨fun i => ?_, fun i j premise => ?_, fun i folds => ?_, ?_⟩
    · rw [seat']
      split
      · chips
      · exact fair.stake_le i
    · have priorB : b.spent - b.stake = g.actor.spent - g.actor.stake := by chips
      rw [seat'] at premise
      rw [seat', seat']
      split at premise
      · rename_i eq
        subst eq
        have := fair.prior_le i g.actorIdx (.inl bets)
        rw [← actor_eq_seat] at this
        split <;> simp_all
      · have := fair.prior_le i j premise
        split
        · rename_i eq
          subst eq
          rw [actor_eq_seat] at priorB
          chips
        · simp_all
    · rw [seat'] at folds ⊢
      split at folds
      · exact absurd folds hb.2.2
      · rename_i other
        simp only [other, ↓reduceIte] at folds ⊢
        rcases fair.folded i folds with zero | less
        · exact .inl zero
        · exact .inr (Nat.lt_of_lt_of_le less grows)
    · by_cases over : (g.seat l).spent ≤ g.actor.spent + chips
      · refine ⟨g.actorIdx, by
          simp only [seat', ↓reduceIte]
          exact hb.2.2, fun i => ?_⟩
        simp only [seat', ↓reduceIte]
        split
        · exact Nat.le_refl _
        · rw [hb.2.1]
          exact Nat.le_trans (top i) over
      · have other : l ≠ g.actorIdx := fun eq => by
          rw [eq, ← actor_eq_seat] at over
          chips
        refine ⟨l, by
          simp only [seat', other, ↓reduceIte]
          exact live, fun i => ?_⟩
        simp only [seat', other, ↓reduceIte]
        split
        · rw [hb.2.1]
          chips
        · exact top i

/-! ### Dealing a street -/

theorem
  seat_mem
    (g : Game n)
    (i : Fin n)
  :
    g.seat i ∈ g.seats.toList
  :=
    by
    simp [seat]

theorem
  seat_nextStreet
    (g : Game n)
    (i : Fin n)
  :
    g.nextStreet.seat i = (g.seat i).resetStake
  :=
    by
    simp [nextStreet, seat]

theorem
  live_nextStreet
    (g : Game n)
  :
    g.nextStreet.live = g.live.map Seat.resetStake
  :=
    by
    simp only [live, nextStreet, Vector.toList_map, List.filter_map]
    rfl

/-- A closed round: no betting seat is in for less than another seat. -/
theorem
  Fair.topped
    {g      : Game n}
    (fair   : g.Fair)
    (closed : g.isEveryoneAlright = true)
    (j      : Fin n)
    (bets   : (g.seat j).state = .betting)
    (i      : Fin n)
  :
    (g.seat i).stake ≤ (g.seat j).stake
  :=
    by
    have liveJ : g.seat j ∈ g.live := List.mem_filter.mpr ⟨g.seat_mem j, by simp [bets]⟩
    obtain ⟨m, top⟩ := g.exists_maxStake
    have le := g.seat_stake_le_maxStake i
    simp only [isEveryoneAlright, Bool.or_eq_true] at closed
    rcases closed with (calling | folding) | shoving
    · simp only [
        isEveryoneCalling,
        isEveryoneMatched,
        Bool.and_eq_true,
        List.all_eq_true,
        List.mem_filter,
        beq_iff_eq
      ] at calling
      rw [calling.2 _ ⟨g.seat_mem j, by simp [bets]⟩]
      exact le
    · by_cases zero : g.maxStake = 0
      · chips
      · have liveM : g.seat m ∈ g.live := List.mem_filter.mpr ⟨g.seat_mem m, by
          cases folds : (g.seat m).state
          · rfl
          · rfl
          · rcases fair.folded m folds with z | lt <;> chips⟩
        simp only [isEveryoneFolding, beq_iff_eq] at folding
        obtain ⟨s, single⟩ := List.length_eq_one_iff.mp folding
        rw [single, List.mem_singleton] at liveJ liveM
        rw [liveJ, ← liveM, top]
        exact le
    · simp only [isEveryoneShoving, List.all_eq_true, beq_iff_eq] at shoving
      have := shoving _ liveJ
      rw [bets] at this
      cases this

/-- Clearing the stakes of a closed round keeps the seats fair. -/
theorem
  Fair.nextStreet
    {g      : Game n}
    (fair   : g.Fair)
    (closed : g.isEveryoneAlright = true)
  :
    g.nextStreet.Fair
  :=
    by
    obtain ⟨l, live, top⟩ := fair.covered
    refine ⟨fun i => ?_, fun i j premise => ?_, fun i _ => ?_, ⟨l, ?_, fun i => ?_⟩⟩
    · rw [seat_nextStreet]
      exact Nat.zero_le _
    · simp only [seat_nextStreet, Seat.resetStake, Nat.lt_irrefl, or_false] at premise ⊢
      have prior := fair.prior_le i j (.inl premise)
      have := fair.topped closed j premise i
      have := fair.stake_le i
      have := fair.stake_le j
      chips
    · rw [seat_nextStreet]
      exact .inl rfl
    · rw [seat_nextStreet]
      exact live
    · simp only [seat_nextStreet, Seat.resetStake]
      exact top i


theorem
  isEveryoneAlright_nextStreet
    {g      : Game n}
    (closed : g.isEveryoneAlright = true)
    (fresh  : g.ticker = 0)
  :
    g.nextStreet.isEveryoneAlright = true
  :=
    by
    have untouched : g.isEveryoneCalling = false := by
      simp [isEveryoneCalling, isEveryoneTouched, fresh]
    have untouched' : g.nextStreet.isEveryoneCalling = false := by
      simp [isEveryoneCalling, isEveryoneTouched, nextStreet, fresh]
    simp only [isEveryoneAlright, untouched, untouched', Bool.false_or] at closed ⊢
    simp only [
      isEveryoneFolding,
      isEveryoneShoving,
      live_nextStreet,
      List.length_map,
      List.all_map
    ] at closed ⊢
    exact closed

/-- A deal keeps the hand sound: the round it closes was matched, and the new one starts at a
betting seat. -/
theorem
  Sound.draw
    {g      : Game n}
    (sound  : g.Sound)
    (closed : g.isEveryoneAlright = true)
    (board  : Board)
  :
    ((g.reveal' board).nextPlayer.nextStreet).Sound
  :=
    by
    set h := g.reveal' board
    refine ⟨(sound.fair.nextStreet closed).congr fun i => ?_, fun open_ => ?_⟩
    · rw [seat_nextStreet, seat_nextStreet, seat_nextPlayer]
      rfl
    · cases alright : h.isEveryoneAlright
      · have := nextPlayer_actor h (exists_betting h alright) alright
        rw [actor_eq_seat, seat_nextStreet]
        exact this
      · have same : h.nextPlayer = h := by
          unfold Game.nextPlayer
          rw [alright]
          rfl
        rw [same, isEveryoneAlright_nextStreet alright rfl] at open_
        cases open_

/-! ### Legal play -/

/-- Every legal action keeps the hand sound. -/
theorem
  Sound.act
    {g     : Game n}
    (sound : g.Sound)
    {a     : Action}
    (legal : g.Legal a)
  :
    (g.act a).Sound
  :=
    by
    have bets : g.isChoice = true → g.actor.state = .betting := fun choice => sound.actor (not_alright choice)
    have bare := legal
    unfold Legal isAllowed at legal
    cases a with
    | check => exact Sound.nextPlayer sound.fair
    | fold =>
      simp only [mayFold, toCall, Bool.and_eq_true] at legal
      have owes : g.actor.stake < g.maxStake := by
        have := of_decide_eq_true legal.2.2
        chips
      exact Sound.nextPlayer (sound.fair.fold (bets legal.1.1) owes)
    | raise chips =>
      simp only [mayRaise, Bool.and_eq_true] at legal
      exact Sound.nextPlayer (sound.fair.bet (bets legal.1.1.1) chips)
    | call chips | blind chips | shove chips =>
      simp only [Bool.and_eq_true] at legal
      first
      | exact Sound.nextPlayer (sound.fair.bet (bets legal.1.1.1) chips)
      | exact Sound.nextPlayer (sound.fair.bet (bets legal.1.1) chips)
    | draw cards =>
      simp only [Game.act]
      split
      · exact sound
      · simp only [mustDeal, Bool.and_eq_true] at legal
        exact sound.draw legal.1.1.1.2 _

/-- Hands reached from `start` by legal play. -/
inductive
  Reachable
    (start : Game n)
  :
    Game n → Prop
  | refl : Reachable start start
  | act {g : Game n} {a : Action} : Reachable start g → g.Legal a → Reachable start (g.act a)

theorem
  Sound.reachable
    {start   : Game n}
    {g       : Game n}
    (sound   : start.Sound)
    (reach   : Reachable start g)
  :
    g.Sound
  :=
    by
    induction reach with
    | refl => exact sound
    | act _ legal ih => exact ih.act legal

/-- A sound hand's largest contribution belongs to a seat still in. -/
theorem
  Sound.covered
    {g     : Game n}
    (sound : g.Sound)
  :
    Showdown.Covered g.ledger.toList
  :=
    by
    rw [ledger, Vector.toList_map]
    obtain ⟨l, live, top⟩ := sound.fair.covered
    refine ⟨_, List.mem_map.mpr ⟨g.seat l, g.seat_mem l, rfl⟩, by simpa [Settlement.live, Settlement.ante] using live,
      fun q mem => ?_⟩
    obtain ⟨s, held, rfl⟩ := List.mem_map.mp mem
    obtain ⟨i, lt, rfl⟩ := List.mem_iff_getElem.mp held
    exact top ⟨i, by simpa using lt⟩


/-! ### From the deal to the showdown -/

theorem
  seat_preblind
    (dealer : Fin n)
    (behind : Vector Chips n)
    (holes  : Vector Hole n)
    (i      : Fin n)
  :
    (preblind dealer behind holes).seat i = Seat.sit (holes[i.val]'i.isLt) (behind[i.val]'i.isLt)
  :=
    by
    simp [preblind, seat]

/-- Before the blinds every seat is betting with nothing in. -/
theorem
  sound_preblind
    (dealer : Fin n)
    (behind : Vector Chips n)
    (holes  : Vector Hole n)
  :
    (preblind dealer behind holes).Sound
  :=
    by
    have at_ := seat_preblind dealer behind holes
    refine ⟨⟨fun i => ?_, fun i j _ => ?_, fun i folds => ?_, ⟨dealer, ?_, fun i => ?_⟩⟩, fun _ => ?_⟩
    all_goals first
      |
        rw [actor_eq_seat, at_]
        rfl
      |
        rw [at_] at folds
        cases folds
      | simp [at_, Seat.sit]

/-- A blind keeps the hand sound while its poster is betting. -/
theorem
  Sound.post
    {g     : Game n}
    (sound : g.Sound)
    (bets  : g.actor.state = .betting)
  :
    g.post.Sound
  :=
    Sound.nextPlayer (sound.fair.bet bets _)

/-- The heads-up root, whatever the cards, is sound. -/
theorem
  sound_rootWith
    (holes : Vector Hole 2)
  :
    (rootWith holes).Sound
  :=
    by
    have first := (sound_preblind 0 #v[buyin, buyin] holes).post (by
      rw [actor_eq_seat, seat_preblind]
      rfl)
    have tick : (preblind 0 #v[buyin, buyin] holes).post.ticker = 1 := rfl
    have untouched : (preblind 0 #v[buyin, buyin] holes).post.isEveryoneTouched = false := by
      simp only [isEveryoneTouched, tick]
      split <;> decide
    refine first.post (first.actor ?_)
    unfold isEveryoneAlright isEveryoneCalling
    rw [untouched]
    rfl

/-- Every hand reached from the heads-up root by legal play is zero-sum, unconditionally. -/
theorem
  settlements_zero_sum_of_reachable
    {holes : Vector Hole 2}
    {g     : Game 2}
    (reach : Reachable (rootWith holes) g)
  :
    ∑ i, g.payoff i = 0
  :=
    g.settlements_zero_sum ((sound_rootWith holes).reachable reach).covered

end Game
end Nlhe
