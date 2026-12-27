import Style
namespace Compute

local notation "ℚ" => Rat

/-- A rational to six decimal places, rounded toward zero. -/
def
  decimal
    (value : ℚ)
  :
    String
  :=
    let scaled := (value * 1000000).num.natAbs / (value * 1000000).den
    let whole  := toString (scaled / 1000000)
    let digits := toString (scaled % 1000000)
    let sign   := if value < 0 then "-" else ""
    sign ++ whole ++ "." ++ "".pushn '0' (6 - digits.length) ++ digits

/-- How many decimal digits a natural number has, without writing it out: its binary length times `log₁₀ 2`, from
below, then counted up to the first power of ten above it. -/
def
  digitCount
    (n : Nat)
  :
    Nat
  :=
    let rec up (k : Nat) : Nat → Nat
      | 0        => k + 1
      | fuel + 1 => if 10 ^ (k + 1) ≤ n then up (k + 1) fuel else k + 1
    up (n.log2 * 30103 / 100000) 4

/-- An integer in full when it is short or `exact`, else its first and last twelve characters and its length. Only
the ends are written out: writing out a number takes time quadratic in its length. -/
def
  abridge
    (value : Int)
    (exact : Bool)
  :
    String
  :=
    let sign   := if value < 0 then "-" else ""
    let count  := digitCount value.natAbs
    let length := sign.length + count
    if exact || length ≤ 60
    then toString value
    else
      let last := toString (value.natAbs % 10 ^ 12)
      sign ++ toString (value.natAbs / 10 ^ (count - (12 - sign.length))) ++ "…" ++ "".pushn '0' (12 - last.length) ++
        last ++ s!" ({length} digits)"

/-- A rational in full, or with the middle of a long numerator and denominator left out. -/
def
  fraction
    (value : ℚ)
    (exact : Bool)
  :
    String
  :=
    abridge value.num exact ++ " / " ++ abridge value.den exact

end Compute
