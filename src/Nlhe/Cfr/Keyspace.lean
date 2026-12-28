import Nlhe.Cfr.Gridded

namespace Nlhe

/-! Counts the public keys the street lookback can reach, per street, at 100bb heads-up: the
abstract tree walked the way training walks it, keyed off the path of edges. -/

namespace Keyspace

/-- Adds a key to a sorted, duplicate-free array. -/
def
  insert
    (keys : Array (List UInt64))
    (key  : List UInt64)
  :
    Array (List UInt64)
  :=
    let rec find (fuel low high : Nat) : Nat :=
      match fuel with
      | 0 => low
      | fuel + 1 =>
        if low < high then
          let mid := (low + high) / 2
          if keys[mid]! < key then find fuel (mid + 1) high else find fuel low mid
        else low
    let i := find 64 0 keys.size
    if keys[i]? == some key then keys else (keys.extract 0 i).push key ++ keys.extract i keys.size

partial def
  walk
    (r     : Regime)
    (stack : List (Node r 2))
    (keys  : Array (Array (List UInt64)))
  :
    Array (Array (List UInt64))
  :=
    match stack with
    | [] => keys
    | x :: rest =>
      if x.game.mustStop then walk r rest keys
      else if x.game.mustDeal then walk r (x.follow .draw :: rest) keys
      else
        let info := x.info
        walk r (info.menu.foldl (fun stack e => x.follow e :: stack) rest)
          (keys.modify x.game.street.toNat fun street => insert street info.key)

/-- Public keys per street: preflop, flop, turn, river. -/
def
  count
    (r : Regime)
  :
    List Nat
  :=
    ((walk r [Node.root r] #[#[], #[], #[], #[]]).map Array.size).toList

end Keyspace
end Nlhe
