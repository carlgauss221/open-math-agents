import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Kernel

namespace OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5500

def prefixPair004 : List ℕ :=
  [574669824898593973831, 648147725985517666303, 842465452428012702013,
   891203123142730227457, 921302829984080986111]

theorem checkedPair004 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair004) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair004) = [61969852675829863788636116635241816841729011] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair004) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair004

def prefixPair005 : List ℕ :=
  [935394667426513682431, 942757631008264484863, 1149339649797187947661,
   1197513616878056488663, 1360574061077725959937]

theorem checkedPair005 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair005) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair005) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair005) = [151673573460866639497602342785233632298923203] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair005

def prefixPair006 : List ℕ :=
  [1371287748987116736511, 1534538522631621049663, 1545350439897193424527,
   1684930904856882839551, 1729323243444820508671]

theorem checkedPair006 : NearSeedBasesChecked2446 (nearSeedPairBases2446 prefixPair006) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedPairBases2446 prefixPair006) = [186482571344629916694667277948814682794975487] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedPairBases2446 prefixPair006) = [] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedPair006

end OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446
