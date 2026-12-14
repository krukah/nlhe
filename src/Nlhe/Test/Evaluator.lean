import Nlhe

open Nlhe

def strength (s : String) : Strength := Strength.of ((Hand.parse? s).getD .empty)

#guard (strength "AsKsQsJsTs").value = .straightFlush .ace
#guard (strength "As2s3s4s5s 9h9d").value = .straightFlush .five
#guard strength "AsAhAdAcKs 2c2d" = ⟨.fourOAK .ace, .ofRanks [.king]⟩
#guard (strength "AsAhAdKcKs 2c3d").value = .fullHouse .ace .king
#guard (strength "AsAhAdKcKsKh 2c").value = .fullHouse .ace .king
#guard strength "As2s9s4s5s Kh Qd" = ⟨.flush .ace, .ofRanks [.nine, .five, .four, .two]⟩
#guard (strength "AsKhQdJcTs 2c3d").value = .straight .ace
#guard (strength "As2h3d4c5s KcKd").value = .straight .five
#guard strength "AsAhAd Kc Qs 2c3d" = ⟨.threeOAK .ace, .ofRanks [.king, .queen]⟩
#guard strength "AsAh 2d2c 3s3h 7d" = ⟨.twoPair .ace .three, .ofRanks [.seven]⟩
#guard strength "AsAh Kd Qc Js 2c3d" = ⟨.onePair .ace, .ofRanks [.king, .queen, .jack]⟩
#guard strength "As Kd Qc Js 9h 2c3d" = ⟨.highCard .ace, .ofRanks [.king, .queen, .jack, .nine]⟩
#guard strength "As2s9s4s5s" > strength "AsKhQdJcTs"
#guard strength "AsAhAdKcKs" > strength "As2s9s4s5s"
#guard strength "AsAh Kd Qc Js" > strength "AdAc Kh Qs Ts"
#guard compare (strength "AsAh Kd Qc Js") (strength "AdAc Kh Qs Jd") = .eq
#guard (Strength.of? .empty).isNone
