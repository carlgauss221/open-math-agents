import Erdos1052Z11NearEighthCorePrimeCatalogPart1
import Erdos1052Z11NearEighthCorePrimeCatalogPart2
import Erdos1052Z11NearEighthCorePrimeCatalogPart3
import Erdos1052Z11NearEighthCorePrimeCatalogPart4
import Erdos1052Z11NearEighthCorePrimeCatalogPart5
import Erdos1052Z11NearEighthCorePrimeCatalogPart6
import Erdos1052Z11NearEighthCorePrimeCatalogPart7
import Erdos1052Z11NearEighthCorePrimeCatalogPart8
import Erdos1052Z11NearEighthCorePrimeCatalogPart9
import Erdos1052Z11NearEighthCorePrimeCatalogPart10

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

open scoped BigOperators
open OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator
  (nearPrimeShapeCandidatesWithBits near_prime_shape_candidate_mem_with_bits)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeTree nearEightPrimeList)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private core_product_covered from Erdos1052Z11NearEighthCoreOrderChecks

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def coreChunks : List (List ℕ) :=
  [ eighthCoreMultipliers.take 1,
    (eighthCoreMultipliers.drop 1).take 1,
    (eighthCoreMultipliers.drop 2).take 1,
    (eighthCoreMultipliers.drop 3).take 1,
    (eighthCoreMultipliers.drop 4).take 1,
    (eighthCoreMultipliers.drop 5).take 2,
    (eighthCoreMultipliers.drop 7).take 1,
    (eighthCoreMultipliers.drop 8).take 1,
    (eighthCoreMultipliers.drop 9).take 1,
    (eighthCoreMultipliers.drop 10).take 2,
    (eighthCoreMultipliers.drop 12).take 2,
    (eighthCoreMultipliers.drop 14).take 3,
    (eighthCoreMultipliers.drop 17).take 3,
    (eighthCoreMultipliers.drop 20).take 3,
    (eighthCoreMultipliers.drop 23).take 3,
    (eighthCoreMultipliers.drop 26).take 4,
    (eighthCoreMultipliers.drop 30).take 4,
    (eighthCoreMultipliers.drop 34).take 4,
    (eighthCoreMultipliers.drop 38).take 3,
    (eighthCoreMultipliers.drop 41).take 3,
    (eighthCoreMultipliers.drop 44).take 5,
    (eighthCoreMultipliers.drop 49).take 5,
    (eighthCoreMultipliers.drop 54).take 7,
    (eighthCoreMultipliers.drop 61).take 8,
    (eighthCoreMultipliers.drop 69).take 9,
    (eighthCoreMultipliers.drop 78).take 16,
    (eighthCoreMultipliers.drop 94).take 20,
    (eighthCoreMultipliers.drop 114).take 4,
    (eighthCoreMultipliers.drop 118).take 20,
    (eighthCoreMultipliers.drop 138).take 20,
    (eighthCoreMultipliers.drop 158).take 9,
    (eighthCoreMultipliers.drop 167).take 20,
    (eighthCoreMultipliers.drop 187).take 20,
    eighthCoreMultipliers.drop 207 ]

private theorem near_eighth_core_rows_check :
    nearEighthCoreRowsCheck eighthCoreMultipliers = true := by
  apply near_eighth_core_check_of_chunks (chunks := coreChunks)
  · decide +kernel
  · simp only [coreChunks, List.all_cons,
      near_eighth_core_chunk_1_check, near_eighth_core_chunk_2_check,
      near_eighth_core_chunk_3_check, near_eighth_core_chunk_4_check,
      near_eighth_core_chunk_5_check, near_eighth_core_chunk_6_check,
      near_eighth_core_chunk_7_check, near_eighth_core_chunk_8_check,
      near_eighth_core_chunk_9_check, near_eighth_core_chunk_10_check,
      near_eighth_core_chunk_11_check, near_eighth_core_chunk_12_check,
      near_eighth_core_chunk_13_check, near_eighth_core_chunk_14_check,
      near_eighth_core_chunk_15_check, near_eighth_core_chunk_16_check,
      near_eighth_core_chunk_17_check, near_eighth_core_chunk_18_check,
      near_eighth_core_chunk_19_check, near_eighth_core_chunk_20_check,
      near_eighth_core_chunk_21_check, near_eighth_core_chunk_22_check,
      near_eighth_core_chunk_23_check, near_eighth_core_chunk_24_check,
      near_eighth_core_chunk_25_check, near_eighth_core_chunk_26_check,
      near_eighth_core_chunk_27_check, near_eighth_core_chunk_28_check,
      near_eighth_core_chunk_29_check, near_eighth_core_chunk_30_check,
      near_eighth_core_chunk_31_check, near_eighth_core_chunk_32_check,
      near_eighth_core_chunk_33_check, near_eighth_core_chunk_34_check,
      List.all_nil, Bool.and_self]

/-- Every prime supported entirely by the near core in the eighth
exterior window belongs to the eighth-prime list. -/
theorem near_eighth_core_candidate_mem {b c w a j : ℕ} {F : Finset ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hwPrime : w.Prime) (hwLo : 58922351164924629223 ≤ w)
    (hwHi : w < 301 * 10 ^ 29) (ha : 1 ≤ a) (hj : j ≤ 29)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (hShape : w + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) : w ∈ nearEightPrimeList := by
  let M := ∏ d ∈ F, d
  have hTwo : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hProductFit : 2 * M ≤ 301 * 10 ^ 29 := calc
    _ ≤ 2 ^ a * 11 ^ j * M := Nat.mul_le_mul_right M
      (hTwo.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    _ = w + 1 := hShape.symm
    _ ≤ _ := Nat.succ_le_of_lt hwHi
  have hM : M ∈ eighthCoreMultipliers := core_product_covered hb hc hF hCard hProductFit
  have hRow := List.all_eq_true.mp near_eighth_core_rows_check M hM
  have hw : w ∈ nearPrimeShapeCandidatesWithBits 105 (301 * 10 ^ 29) 29 M :=
    near_prime_shape_candidate_mem_with_bits hwPrime hwLo hwHi (by decide +kernel) ha hj hShape
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hRow w hw)

#print axioms near_eighth_core_candidate_mem

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
