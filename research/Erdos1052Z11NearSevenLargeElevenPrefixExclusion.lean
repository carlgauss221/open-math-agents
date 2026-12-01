import Erdos1052Z11ElevenGcdResidueCheck
import Erdos1052Z11ElevenIndexWheelProduct
import Erdos1052Z11NearNineCatalogData
import Erdos1052Z11NearEighteenElevenHalfCases
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSevenLargeElevenPrefixExclusion

open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991
  (closePrimes coreWith2179742219647188991)
open OMA.Erdos1052Z11Core45ElevenExponentCases (fourteen_exterior_and_eleven_cases)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearNineCatalogData (nearNinePrimeList)
open OMA.Erdos1052Z11NearEighteenElevenHalfCases (core45_near_eighteen_eleven_half_cases)
open OMA.Erdos1052Z11NearEighteenDenominatorModel (core45_near_eighteen_exponents_bounded)
open OMA.Erdos1052Z11ElevenGcdResidueCheck
  (elevenGcdResidueCheck eleven_seed_not_dvd_of_gcd_residue_check)
open OMA.Erdos1052Z11ElevenIndexWheelProduct
  (elevenHalfIndexWheelProduct eleven_half_index_wheel_product_odd eleven_half_index_dvd_wheel_product)
open private nearNinePrimeTreePart1 nearNinePrimeTreePart2 nearNinePrimeTreePart3 nearNinePrimeTreePart4
  nearNinePrimeTreePart5 nearNinePrimeTreePart6 nearNinePrimeTreePart7 nearNinePrimeTreePart8
  from Erdos1052Z11NearNineCatalogData

set_option maxRecDepth 24000
set_option maxHeartbeats 12000000

private def elevenPrefixCheck (q : ℕ) : Bool :=
  decide (122 < q) && elevenGcdResidueCheck elevenHalfIndexWheelProduct q

private theorem close_checked :
    ∀ q ∈ closePrimes, elevenPrefixCheck q = true := by
  decide +kernel

private theorem near_nine_part_1_checked :
    nearNinePrimeTreePart1.toList.all elevenPrefixCheck = true := by
  decide +kernel

private theorem near_nine_part_2_checked :
    nearNinePrimeTreePart2.toList.all elevenPrefixCheck = true := by
  decide +kernel

private theorem near_nine_part_3_checked :
    nearNinePrimeTreePart3.toList.all elevenPrefixCheck = true := by
  decide +kernel

private theorem near_nine_part_4_checked :
    nearNinePrimeTreePart4.toList.all elevenPrefixCheck = true := by
  decide +kernel

private theorem near_nine_part_5_checked :
    nearNinePrimeTreePart5.toList.all elevenPrefixCheck = true := by
  decide +kernel

private theorem near_nine_part_6_checked :
    nearNinePrimeTreePart6.toList.all elevenPrefixCheck = true := by
  decide +kernel

private theorem near_nine_part_7_checked :
    nearNinePrimeTreePart7.toList.all elevenPrefixCheck = true := by
  decide +kernel

private theorem near_nine_part_8_checked :
    nearNinePrimeTreePart8.toList.all elevenPrefixCheck = true := by
  decide +kernel

private theorem near_nine_checked : nearNinePrimeList.all elevenPrefixCheck = true := by
  change (((nearNinePrimeTreePart1.toList ++ nearNinePrimeTreePart2.toList) ++
      (nearNinePrimeTreePart3.toList ++ nearNinePrimeTreePart4.toList)) ++
      ((nearNinePrimeTreePart5.toList ++ nearNinePrimeTreePart6.toList) ++
        (nearNinePrimeTreePart7.toList ++ nearNinePrimeTreePart8.toList))).all
      elevenPrefixCheck = true
  simp only [List.all_append, near_nine_part_1_checked, near_nine_part_2_checked,
    near_nine_part_3_checked, near_nine_part_4_checked, near_nine_part_5_checked,
    near_nine_part_6_checked, near_nine_part_7_checked, near_nine_part_8_checked, Bool.and_self]

/-- The close prime and the next nine catalogued exterior primes avoid the
eleven seed at every admissible half-index through 62317. -/
theorem near_prefix_prime_not_dvd_eleven {q t : ℕ} (hq : q.Prime)
    (hqMem : q ∈ closePrimes ∨ q ∈ nearNinePrimeList)
    (htLo : 191 ≤ t) (htHi : t ≤ 62317)
    (htCases : t.Prime ∨ t = 191 ^ 2 ∨ t = 191 * 193 ∨ t = 193 ^ 2) :
    ¬ q ∣ 1 + 11 ^ (2 * t) := by
  obtain ⟨htOdd, htDvd⟩ := eleven_half_index_dvd_wheel_product htLo htHi htCases
  have hChecked : elevenPrefixCheck q = true :=
    hqMem.elim (close_checked q) (List.all_eq_true.mp near_nine_checked q)
  obtain ⟨hqLo, hResidue⟩ := Bool.and_eq_true_iff.mp hChecked
  exact eleven_seed_not_dvd_of_gcd_residue_check hq (of_decide_eq_true hqLo)
    eleven_half_index_wheel_product_odd htOdd htDvd hResidue

/-- With seven large exteriors, every actual prime in the close-prime
and nine-prime catalog avoids the raw eleven seed. -/
theorem core45_near_prefix_prime_not_dvd_eleven_at_seven_large {n b c q : ℕ}
    (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 11)
    (hm4 : padicValNat 2 n % 4 = 2) (he4 : n.factorization 11 % 4 = 2)
    (hb : b ∈ partners) (hCore : coreWith2179742219647188991 b ⊆ n.primeFactors)
    (hc : c ∈ closePrimes) (hcD : c ∣ n) :
    let P := (n.primeFactors.erase 2).filter (fun p => ¬ p ∈ ({11} : Finset ℕ))
    let T := P \ coreWith2179742219647188991 b
    let G := T.filter (fun p => 10 ^ 45 < p)
    T.card ≤ 18 → G.card = 7 → q.Prime → (q ∈ closePrimes ∨ q ∈ nearNinePrimeList) →
      ¬ q ∣ 1 + 11 ^ n.factorization 11 := by
  intro P T G hCount hG hq hqMem
  let t := n.factorization 11 / 2
  have htLo : 191 ≤ t := by
    rcases (fourteen_exterior_and_eleven_cases h hS hm4 he4 hb hCore).2.2 with he | he | he <;>
      dsimp only [t] <;> omega
  have heHi := (core45_near_eighteen_exponents_bounded h hS hm4 he4 hb hCore hc hcD hCount hG).2
  have htHi : t ≤ 62317 := by dsimp only [t]; omega
  have htCases := core45_near_eighteen_eleven_half_cases h hS hm4 he4 hb hCore hc hcD hCount hG
  have he : n.factorization 11 = 2 * t := by dsimp only [t]; omega
  rw [he]
  exact near_prefix_prime_not_dvd_eleven hq hqMem htLo htHi htCases

#print axioms near_prefix_prime_not_dvd_eleven
#print axioms core45_near_prefix_prime_not_dvd_eleven_at_seven_large

end OMA.Erdos1052Z11NearSevenLargeElevenPrefixExclusion
