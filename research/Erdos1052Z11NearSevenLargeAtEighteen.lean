import Erdos1052Z11NearEightLargeClosureOfChecks
import Erdos1052Z11NearEightLargeFirstNearVerified
import Erdos1052Z11NearEightLargeFirstFartherVerified
import Erdos1052Z11NearEightLargeSecondNearVerified
import Erdos1052Z11NearEightLargeSecondFartherVerified

namespace OMA.Erdos1052Z11NearSevenLargeAtEighteen

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearEightLargeWindows (nearEightLargeMayFillGap)
open OMA.Erdos1052Z11NearEightLargeLateTraversal (nearEightLargeAtSixth)
open OMA.Erdos1052Z11NearEightLargePrefixTraversal
  (nearEightLargeProfileCheck near_eight_large_first_near_checked near_eight_large_first_farther_checked
    near_eight_large_second_near_checked near_eight_large_second_farther_checked)
open OMA.Erdos1052Z11NearEightLargeClosureOfChecks (core45_near_seven_large_of_profile_check)

set_option maxRecDepth 16000
set_option maxHeartbeats 6500000

theorem near_eight_large_profiles_checked {b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    nearEightLargeProfileCheck nearEightLargeMayFillGap nearEightLargeAtSixth b c = true := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact near_eight_large_first_near_checked
  · exact near_eight_large_first_farther_checked
  · exact near_eight_large_second_near_checked
  · exact near_eight_large_second_farther_checked

/-- In each close-prime profile, at most eighteen simple exteriors leave
exactly seven above 10^45. -/
theorem core45_near_seven_large_at_eighteen {n b c : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    T.card ≤ 18 → (T.filter (fun p => 10 ^ 45 < p)).card = 7 :=
  core45_near_seven_large_of_profile_check h hS hm4 he4 hb hCore hc hcD
    (near_eight_large_profiles_checked hb hc)

#print axioms near_eight_large_profiles_checked
#print axioms core45_near_seven_large_at_eighteen

end OMA.Erdos1052Z11NearSevenLargeAtEighteen
