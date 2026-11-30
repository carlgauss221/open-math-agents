import Erdos1052Z11NearEightCandidateRows

namespace OMA.Erdos1052Z11NearEightCandidates

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 34000
set_option maxHeartbeats 50000000

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

theorem near_eight_source_rows_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    nearEightSourceRowsChecked b c := by
  simp only [partners, Finset.mem_insert, Finset.mem_singleton] at hb
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;> decide +kernel

end OMA.Erdos1052Z11NearEightCandidates
