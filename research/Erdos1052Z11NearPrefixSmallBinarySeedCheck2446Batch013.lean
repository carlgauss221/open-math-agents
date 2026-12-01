import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Kernel

namespace OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5500

def prefixPair010 : List ℕ :=
  [10884592478940280645777, 10953302443211727306751, 10970302006087645134847,
   11514279657385052751871, 13479447061990845223993]

theorem checkedPair010 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair010) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair010) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair010) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair010

def prefixPair011 : List ℕ :=
  [17383762203182467708417, 17520646718308761651703, 17856397159012483403551,
   18505519322966204489971, 19606468684492554823507]

theorem checkedPair011 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair011) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair011) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair011) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair011

end OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446
