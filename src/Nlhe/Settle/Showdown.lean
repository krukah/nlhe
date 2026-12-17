import Nlhe.Settle.Settlement

namespace Nlhe

/-- Pot distribution in progress. Works down the strength tiers: take the strongest hand not
yet paid, pay it the side pot it is eligible for, split among equals, repeat. The ledger is
read and never written; only `rewards` moves. -/
structure
  Showdown
  where
    /-- What each seat risked, and with what hand. -/
    ledger       : List Settlement
    /-- Chips paid to each seat so far. -/
    rewards      : List Chips
    distributing : Chips := 0
    distributed  : Chips := 0
    /-- Key of the tier being paid; none before the first. -/
    best         : Option Nat := none

namespace Showdown

/-- A live hand below the tier just paid. -/
def
  candidate
    (s : Showdown)
    (p : Settlement)
  :
    Bool
  :=
    p.live && s.best.all fun best => p.strength.key < best

/-- The strongest live hand below the tier just paid. -/
def
  strongest
    (s : Showdown)
  :
    Option Nat
  :=
    ((s.ledger.filter s.candidate).map (·.strength.key)).max?

/-- Whether a seat is paid in the current tier at the current level. -/
def
  wins
    (s : Showdown)
    (p : Settlement)
  :
    Bool
  :=
    p.live && s.best == some p.strength.key && decide (p.pnl.risked > s.distributed)

/-- Chips every seat put in between the last level and this one. -/
def
  winnings
    (s : Showdown)
  :
    Chips
  :=
    (s.ledger.map fun p => min p.pnl.risked s.distributing - s.distributed).sum

/-- Pays shares in seat order, the odd chips to the first seats. -/
def
  pay
    (s     : Showdown)
    (share : Chips)
  :
    Nat → List Settlement → List Chips → List Chips
  | bonus, p :: seats, r :: rewards =>
    if s.wins p then (r + share + if bonus > 0 then 1 else 0) :: pay s share (bonus - 1) seats rewards
    else r :: pay s share bonus seats rewards
  | _, _, rewards => rewards

def
  distribute
    (s : Showdown)
  :
    Showdown
  :=
    let n := (s.ledger.filter s.wins).length
    if n = 0 then s else { s with rewards := s.pay (s.winnings / n) (s.winnings % n) s.ledger s.rewards }

def
  isComplete
    (s : Showdown)
  :
    Bool
  :=
    (s.ledger.map (·.pnl.risked)).sum == s.rewards.sum

/-- Closes the level just paid. -/
def
  mark
    (s : Showdown)
  :
    Showdown
  :=
    { s with distributed := s.distributing }

/-- Pays the tier up to the next level. -/
def
  level
    (s      : Showdown)
    (amount : Chips)
  :
    Showdown
  :=
    { s.mark with distributing := amount }.distribute

/-- One tier's side pots, lowest level first. A tier has at most one level per seat. -/
def
  pots
  :
    Nat → Showdown → Showdown
  | 0, s => s
  | fuel + 1, s =>
    match ((s.ledger.filter s.mark.wins).map (·.pnl.risked)).min? with
    | none => s.mark
    | some amount => if (s.level amount).isComplete then s.level amount else pots fuel (s.level amount)

/-- Pays one whole tier. -/
def
  enter
    (s    : Showdown)
    (best : Nat)
  :
    Showdown
  :=
    pots s.ledger.length { s with best := some best }

/-- Every tier, strongest first. A showdown has at most one tier per seat. -/
def
  tiers
  :
    Nat → Showdown → Showdown
  | 0, s => s
  | fuel + 1, s =>
    match s.strongest with
    | none => s
    | some best => if (s.enter best).isComplete then s.enter best else tiers fuel (s.enter best)

/-- Runs the showdown to its end. -/
def
  run
    (ledger : List Settlement)
  :
    Showdown
  :=
    tiers ledger.length { ledger, rewards := List.replicate ledger.length 0 }

/-- Distributes every chip: side pots, split pots, nothing to a folded hand. -/
def
  settle
    (ledger : List Settlement)
  :
    List Settlement
  :=
    List.zipWith Settlement.add ledger (run ledger).rewards

end Showdown
end Nlhe
