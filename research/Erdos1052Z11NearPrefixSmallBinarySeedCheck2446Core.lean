import Erdos1052Z11NearPrefixSmallBinarySeedCheck2446Kernel

namespace OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446

set_option maxRecDepth 26000
set_option maxHeartbeats 16000000
set_option exponentiation.threshold 5500



theorem checkedCore : NearSeedBasesChecked2446 (nearSeedCoreProducts2446) := by
  intro t ht
  rcases ht with rfl | rfl
  · have hRows : nearSeedCandidateRows2446 2657 (nearSeedCoreProducts2446) = [1, 13190250401869355753817504495750969652373777, 970638195671699120886952591201] := by
      decide +kernel
    rw [hRows]
    decide +kernel
  · have hRows : nearSeedCandidateRows2446 2659 (nearSeedCoreProducts2446) = [1, 1310417219848310271964299685076665368337, 95649438314779200138549926281070059935977, 1067224821572975082373667685205213818461443] := by
      decide +kernel
    rw [hRows]
    decide +kernel

#print axioms checkedCore

end OMA.Erdos1052Z11NearPrefixSmallBinarySeedCheck2446
