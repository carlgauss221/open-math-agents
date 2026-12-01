import Erdos1052Z11NearPrefixWeightCheck457FirstNearChecked
import Erdos1052Z11NearPrefixWeightCheck457FirstFartherChecked
import Erdos1052Z11NearPrefixWeightCheck457SecondNearChecked
import Erdos1052Z11NearPrefixWeightCheck457SecondFartherChecked

namespace OMA.Erdos1052Z11NearPrefixWeightCheck457

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

/-- The four close profiles exclude a prefix of total binary weight at least 458. -/
theorem near_prefix_profile_checked_457 {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    nearPrefixProfileCheck457 b c = true := by
  have hB : b = 57541523965341613 ∨ b = 57541523968855453 := by
    simpa only [partners, Finset.mem_insert, Finset.mem_singleton] using hb
  have hC : c = 25364273089539473407 ∨ c = 40509232342592651263 := by
    simpa only [closePrimes, Finset.mem_insert, Finset.mem_singleton] using hc
  rcases hB with rfl | rfl <;> rcases hC with rfl | rfl
  · exact near_prefix_profile_0_checked_457
  · exact near_prefix_profile_1_checked_457
  · exact near_prefix_profile_2_checked_457
  · exact near_prefix_profile_3_checked_457

#print axioms near_prefix_profile_checked_457

end OMA.Erdos1052Z11NearPrefixWeightCheck457
