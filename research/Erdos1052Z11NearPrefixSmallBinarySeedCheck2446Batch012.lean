import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Kernel

namespace OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5500

def prefixPair007 : List ℕ :=
  [1994594657339799240703, 2190080839788595206463, 2450808588881491496767,
   2721148123422585257983, 3011361496229313396223]

theorem checkedPair007 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair007) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair007) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair007) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair007

def prefixPair008 : List ℕ :=
  [4380161736887551497871, 4633559988187553595391, 5185181805469602894847,
   6493253910922105192447, 6586324892829310687651]

theorem checkedPair008 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair008) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair008) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair008) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair008

def prefixPair009 : List ℕ :=
  [7542082625862726303871, 8439961874473915773151, 9194717198377503581287,
   9803234355525965987071, 9803234355530954362111]

theorem checkedPair009 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair009) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair009) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair009) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair009

end OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446
