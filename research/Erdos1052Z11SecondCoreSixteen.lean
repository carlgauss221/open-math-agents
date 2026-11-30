import Erdos1052Z11SixteenExteriorSupport
import Erdos1052Z11NearModuloOrderedGap
import Erdos1052Z11NearMixedSecondNearVerified
import Erdos1052Z11NearSquareSecondFartherVerified

namespace OMA.Erdos1052Z11SecondCoreSixteen

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourteenElevenSmall (near_ordered_ninth_gap_of_profile_check)
open OMA.Erdos1052Z11NearModuloOrderedGap (near_ordered_ninth_gap_of_mixed_head_checks)
open OMA.Erdos1052Z11NearSquareNumerics (mixedSecondNear_head_checks squareSecondFarther_verified)
open OMA.Erdos1052Z11SixteenExteriorSupport (core45_sixteen_exterior_primes_of_ordered_gaps)

/-- The second original core requires sixteen simple exteriors with either close prime present or with both absent. -/
theorem second_core_requires_sixteen_exteriors {n : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hCore : coreWith2179742219647188991 57541523968855453 ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    16 ≤ (P \ coreWith2179742219647188991 57541523968855453).card := by
  have hb : 57541523968855453 ∈ partners := by decide +kernel
  apply core45_sixteen_exterior_primes_of_ordered_gaps h hS hm4 he4 hb hCore
  intro c hc
  simp only [closePrimes, Finset.mem_insert, Finset.mem_singleton] at hc
  rcases hc with rfl | rfl
  · exact near_ordered_ninth_gap_of_mixed_head_checks
        (fun head hMem => mixedSecondNear_head_checks (head := head) hMem)
  · exact near_ordered_ninth_gap_of_profile_check squareSecondFarther_verified

end OMA.Erdos1052Z11SecondCoreSixteen
