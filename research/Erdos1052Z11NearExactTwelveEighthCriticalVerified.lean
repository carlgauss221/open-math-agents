import Erdos1052Z11NearExactTwelveEighthCriticalFirstNearVerified
import Erdos1052Z11NearExactTwelveEighthCriticalFirstFartherVerified
import Erdos1052Z11NearExactTwelveEighthCriticalSecondNearVerified
import Erdos1052Z11NearExactTwelveEighthCriticalSecondFartherVerified

namespace OMA.Erdos1052Z11NearExactTwelveEighthCritical

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)

theorem critical_profile_check {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    criticalProfileCheck b c = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact firstNear_critical_profile_check
  · exact firstFarther_critical_profile_check
  · exact secondNear_critical_profile_check
  · exact secondFarther_critical_profile_check

#print axioms critical_profile_check
#print axioms critical_eighth_window_of_checks

end OMA.Erdos1052Z11NearExactTwelveEighthCritical
