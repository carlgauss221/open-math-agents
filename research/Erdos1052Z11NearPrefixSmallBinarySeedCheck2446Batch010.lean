import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Kernel

namespace OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5500

def prefixPair001 : List ℕ :=
  [70243201813508792023, 81018465710462545231, 104485412229994807747,
   111400390403704158943, 117845041088275939327]

theorem checkedPair001 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair001) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair001) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair001) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair001

def prefixPair002 : List ℕ :=
  [177917354031751407391, 202913604079687311403, 222800780807521697791,
   314422407899058274303, 342821937246779184127]

theorem checkedPair002 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair002) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair002) = [10342365511250284628124603881896736757672961] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair002) = [223252544472982129826303572737400513886379563] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair002

def prefixPair003 : List ℕ :=
  [383634630657928331263, 421232720687428272127, 487300670404803166207,
   498650091216252698623, 527497616439822516223]

theorem checkedPair003 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair003) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair003) = [111176354995884341485748972916126212457398497] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair003) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair003

end OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446
