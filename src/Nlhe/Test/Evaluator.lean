import Nlhe

open Nlhe

def
  strength
    (s : String)
  :
    Strength
  :=
    (((Hand.parse? s).getD .empty) |> Strength.of?).getD default

#guard (strength "AsKsQsJsTs").value = .straightFlush .ace
#guard (strength "As2s3s4s5s 9h9d").value = .straightFlush .five
#guard strength "AsAhAdAcKs 2c2d" = .mk (.fourOAK .ace) (.ofRanks [.king])
#guard (strength "AsAhAdKcKs 2c3d").value = .fullHouse .ace .king
#guard (strength "AsAhAdKcKsKh 2c").value = .fullHouse .ace .king
#guard strength "As2s9s4s5s Kh Qd" = .mk (.flush .ace) (.ofRanks [.nine, .five, .four, .two])
#guard (strength "AsKhQdJcTs 2c3d").value = .straight .ace
#guard (strength "As2h3d4c5s KcKd").value = .straight .five
#guard strength "AsAhAd Kc Qs 2c3d" = .mk (.threeOAK .ace) (.ofRanks [.king, .queen])
#guard strength "AsAh 2d2c 3s3h 7d" = .mk (.twoPair .ace .three) (.ofRanks [.seven])
#guard strength "AsAh Kd Qc Js 2c3d" = .mk (.onePair .ace) (.ofRanks [.king, .queen, .jack])
#guard strength "As Kd Qc Js 9h 2c3d" = .mk (.highCard .ace) (.ofRanks [.king, .queen, .jack, .nine])
#guard strength "As2s9s4s5s" > strength "AsKhQdJcTs"
#guard strength "AsAhAdKcKs" > strength "As2s9s4s5s"
#guard strength "AsAh Kd Qc Js" > strength "AdAc Kh Qs Ts"
#guard compare (strength "AsAh Kd Qc Js") (strength "AdAc Kh Qs Jd") = .eq
#guard (Strength.of? .empty).isNone

/-! The engine's `evaluator.rs` and `strength.rs` tests. -/

def
  is
    (s     : String)
    (value : Ranking)
    (kicks : List Rank)
  :
    Bool
  :=
    strength s == .mk value (.ofRanks kicks)

#guard is "As Kh Qd Jc 9s" (.highCard .ace) [.king, .queen, .jack, .nine]
#guard is "As Ah Kd Qc Js" (.onePair .ace) [.king, .queen, .jack]
#guard is "As Ah Kd Kc Qs" (.twoPair .ace .king) [.queen]
#guard is "As Ah Ad Kc Qs" (.threeOAK .ace) [.king, .queen]
#guard is "Ts Jh Qd Kc As" (.straight .ace) []
#guard is "As Ks Qs Js 9s" (.flush .ace) [.king, .queen, .jack, .nine]
#guard is "2s 2h 2d 3c 3s" (.fullHouse .two .three) []
#guard is "As Ah Ad Ac Ks" (.fourOAK .ace) [.king]
#guard is "Ts Js Qs Ks As" (.straightFlush .ace) []
#guard is "As 2h 3d 4c 5s" (.straight .five) []
#guard is "As 2s 3s 4s 5s" (.straightFlush .five) []
#guard is "As Ah Kd Kc Qs Jh 9d" (.twoPair .ace .king) [.queen]
#guard is "4h 6h 7h 8h 9h Ts" (.flush .nine) [.eight, .seven, .six, .four]
#guard is "Kh Ah Ad As Ks Qs Js 9s" (.fullHouse .ace .king) []
#guard is "As Ah Ad Ac Ks Kh Qd" (.fourOAK .ace) [.king]
#guard is "Ts Js Qs Ks As Ah Ad Ac" (.straightFlush .ace) []
#guard is "As 2s 3h 4d 5c 6s" (.straight .six) []
#guard is "As Ah Kd Kc Qs Qh Jd" (.twoPair .ace .king) [.queen]
#guard is "As Ah Ad Kc Ks Kh Qd" (.fullHouse .ace .king) []

def
  ladder
  :
    List String
  :=
    [
      "As Kh Qd Jc 9s",
      "2s 2h Kd Qc Js",
      "2s 2h 3d 3c Js",
      "2s 2h 2d Qc Js",
      "2s 3h 4d 5c 6s",
      "2s 4s 6s 8s Ts",
      "2s 2h 2d 3c 3s",
      "2s 2h 2d 2c 3s",
      "2s 3s 4s 5s 6s"
    ]

#guard (ladder.zip ladder.tail).all fun (low, high) => strength high > strength low
#guard strength "7c7h 2s5s5c7sKs" > strength "QsQh 2s5s5c7sKs"
#guard strength "As8c 7dJc5c4c3c" > strength "Ks6c 7dJc5c4c3c"
#guard strength "As Ts 4s 3s 2s 7h 8d" > strength "As 9s 4s 3s 2s Kh Qd"
#guard strength "As8c 7dJc5c4c3c" = strength "As8c 2dJc5c4c3c"
#guard strength "5d5h Jh9h4h6h2s" > strength "3h3c Jh9h4h6h2s"
#guard strength "ThAd 4hAc9hJhQh" > strength "7h7d 4hAc9hJhQh"
