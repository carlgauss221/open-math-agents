import Erdos1052Z11SixteenExteriorSupport
import Erdos1052Z11NearModuloOrderedGap
import Erdos1052Z11NearModuloFirstNearVerified
import Erdos1052Z11NearMixedFirstFartherVerified
import Erdos1052Z11NearMixedSecondNearVerified
import Erdos1052Z11NearSquareSecondFartherVerified

namespace OMA.Erdos1052Z11SixteenExteriorPrimes

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11NearFourteenElevenSmall
  (NearOrderedNinthGap near_ordered_ninth_gap_of_profile_check)
open OMA.Erdos1052Z11NearModuloOrderedGap
  (near_ordered_ninth_gap_of_modulo_profile near_ordered_ninth_gap_of_mixed_head_checks)
open OMA.Erdos1052Z11NearSquareNumerics
open OMA.Erdos1052Z11SixteenExteriorSupport (core45_sixteen_exterior_primes_of_ordered_gaps)

theorem near_fourteen_gap_profiles_checked {n b c : ℕ} (hb : b ∈ partners) (hc : c ∈ closePrimes) :
    NearOrderedNinthGap n b c := by
  simp only [partners, closePrimes, Finset.mem_insert, Finset.mem_singleton] at hb hc
  rcases hb with rfl | rfl <;> rcases hc with rfl | rfl
  · exact near_ordered_ninth_gap_of_modulo_profile squareFirstNear_verified
  · exact near_ordered_ninth_gap_of_mixed_head_checks
        (fun head hMem => mixedFirstFarther_head_checks (head := head) hMem)
  · exact near_ordered_ninth_gap_of_mixed_head_checks
        (fun head hMem => mixedSecondNear_head_checks (head := head) hMem)
  · exact near_ordered_ninth_gap_of_profile_check squareSecondFarther_verified

/-- Both 45-prime cores require at least sixteen simple exterior primes. -/
theorem core45_requires_sixteen_exteriors {n b : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    16 ≤ (P \ coreWith2179742219647188991 b).card :=
  core45_sixteen_exterior_primes_of_ordered_gaps h hS hm4 he4 hb hCore
    (fun c hc => near_fourteen_gap_profiles_checked (c := c) hb hc)

end OMA.Erdos1052Z11SixteenExteriorPrimes
