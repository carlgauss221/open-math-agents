import Erdos1052Z11NearEightCandidateRows

namespace OMA.Erdos1052Z11NearEightCandidates

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 34000
set_option maxHeartbeats 50000000

theorem near_eight_second_core_checked {c : ℕ} (hc : c ∈ closePrimes) :
    nearEightCoreRowsChecked 57541523968855453 c := by
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl <;> decide +kernel

end OMA.Erdos1052Z11NearEightCandidates
