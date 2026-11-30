import Erdos1052Z11NearExactTenSixthCoreSieve

namespace OMA.Erdos1052Z11NearExactTenSixthCoreCandidates

open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

set_option maxRecDepth 34000
set_option maxHeartbeats 0
set_option exponentiation.threshold 512

private theorem checked_near (i : Fin (highMultiplierList 57541523968855453 25364273089539473407).length)
    (j : Fin 28) : highCoreRow 57541523968855453 25364273089539473407
      ((highMultiplierList 57541523968855453 25364273089539473407).get i) j = true := by
  revert j
  fin_cases i <;> decide +kernel

private theorem checked_farther (i : Fin (highMultiplierList 57541523968855453 40509232342592651263).length)
    (j : Fin 28) : highCoreRow 57541523968855453 40509232342592651263
      ((highMultiplierList 57541523968855453 40509232342592651263).get i) j = true := by
  revert j
  fin_cases i <;> decide +kernel

theorem near_exact_ten_sixth_second_high_core_rows {c : ℕ} (hc : c ∈ closePrimes)
    (i : Fin (highMultiplierList 57541523968855453 c).length) (j : Fin 28) :
    highCoreRow 57541523968855453 c ((highMultiplierList 57541523968855453 c).get i) j = true := by
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact checked_near i j
  · exact checked_farther i j

end OMA.Erdos1052Z11NearExactTenSixthCoreCandidates
