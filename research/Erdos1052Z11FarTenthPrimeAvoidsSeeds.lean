import Erdos1052Z11PrimeWindowProductWindows
import Erdos1052Z11FarTenthPrimeCandidates
import Erdos1052Z11ElevenGcdResidueCheck

namespace OMA.Erdos1052Z11FarTenthPrimeAvoidsSeeds

open OMA.Erdos1052Z11FarTenthShapeCatalog (farTenthShapeList far_tenth_shape_tree_valid)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarTenthPrimeCandidates (farTenthPrimeCandidates far_tenth_prime_candidate_mem)
open OMA.Erdos1052Z11NearElevenWidePrimeIndexCheck
  (nearElevenWidePrimeRange near_eleven_wide_prime_index_pass_iff)
open OMA.Erdos1052Z11PrimeWindowDivisorProduct (binaryPrimeWindowProduct elevenPrimeWindowProduct)
open OMA.Erdos1052Z11ElevenGcdResidueCheck
  (evenSeedGcdResidueCheck even_seed_not_dvd_of_gcd_residue_check)

set_option Elab.async false
set_option maxRecDepth 26000
set_option maxHeartbeats 15000000

private def avoidsBothSeedCheck (a : ℕ) : Bool :=
  evenSeedGcdResidueCheck 2 40 binaryPrimeWindowProduct.product a &&
    evenSeedGcdResidueCheck 11 52 elevenPrimeWindowProduct.product a

private theorem catalog_checked : farTenthPrimeCandidates.all avoidsBothSeedCheck = true := by
  decide +kernel

private theorem odd_of_prime_window {t start length : ℕ}
    (hLo : 2 < start) (hHi : start + length ≤ 245818)
    (ht : t ∈ nearElevenWidePrimeRange start length) : Odd t := by
  obtain ⟨hMem,hPass⟩ := List.mem_filter.mp ht
  obtain ⟨htLo,htHi⟩ := List.mem_range'_1.mp hMem
  have htPrime := (near_eleven_wide_prime_index_pass_iff (by omega : t ≤ 245817)).mp hPass
  exact htPrime.odd_of_ne_two (by omega)

/-- Prime entries in the far tenth-shape catalog cannot divide either seed
throughout the checked binary and eleven prime half-index windows. -/
theorem far_tenth_catalog_prime_avoids_both_seeds {a s t : ℕ}
    (ha : a.Prime) (hShape : a ∈ farTenthShapeList)
    (hs : s ∈ nearElevenWidePrimeRange 2503 104333)
    (ht : t ∈ nearElevenWidePrimeRange 191 245627) :
    (¬ a ∣ 1 + 2 ^ (2 * s)) ∧ (¬ a ∣ 1 + 11 ^ (2 * t)) := by
  have hMem := far_tenth_prime_candidate_mem ha hShape
  have hChecks := List.all_eq_true.mp catalog_checked a hMem
  have haLo := ((CoreTree.valid_spec far_tenth_shape_tree_valid).2.2 a hShape).1
  have hsOdd := odd_of_prime_window (by decide : (2 : ℕ) < 2503) (by decide) hs
  have htOdd := odd_of_prime_window (by decide : (2 : ℕ) < 191) (by decide) ht
  rw [avoidsBothSeedCheck,Bool.and_eq_true] at hChecks
  exact ⟨even_seed_not_dvd_of_gcd_residue_check ha (by decide : 0 < (2 : ℕ))
      ((by decide : (2 : ℕ) ^ 2 + 1 < 58922351164924629223).trans_le haLo)
      binaryPrimeWindowProduct.odd hsOdd (binaryPrimeWindowProduct.covers s hs) hChecks.1,
    even_seed_not_dvd_of_gcd_residue_check ha (by decide : 0 < (11 : ℕ))
      ((by decide : (11 : ℕ) ^ 2 + 1 < 58922351164924629223).trans_le haLo)
      elevenPrimeWindowProduct.odd htOdd (elevenPrimeWindowProduct.covers t ht) hChecks.2⟩

#print axioms far_tenth_catalog_prime_avoids_both_seeds

end OMA.Erdos1052Z11FarTenthPrimeAvoidsSeeds
