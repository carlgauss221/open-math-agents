import Erdos1052Z11NearSeventhCorePrimeCatalogPart1
import Erdos1052Z11NearSeventhCorePrimeCatalogPart2
import Erdos1052Z11NearSeventhCorePrimeCatalogPart3
import Erdos1052Z11NearSeventhCorePrimeCatalogPart4
import Erdos1052Z11NearSeventhCorePrimeCatalogPart5
import Erdos1052Z11NearSeventhCorePrimeCatalogPart6
import Erdos1052Z11NearSeventhCorePrimeCatalogPart7
import Erdos1052Z11NearSeventhCorePrimeCatalogPart8

namespace OMA.Erdos1052Z11NearSeventhCorePrimeCatalog

open scoped BigOperators
open OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator
  (nearPrimeShapeCandidates near_prime_shape_candidate_mem)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeTree nearSevenPrimeList)
open OMA.Erdos1052Z11NearMinimumSupport (availableFactors)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open private core_product_covered from Erdos1052Z11NearSeventhCoreOrderChecks

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def coreChunks : List (List ℕ) :=
  [ seventhCoreMultipliers.take 1,
    (seventhCoreMultipliers.drop 1).take 2,
    (seventhCoreMultipliers.drop 3).take 1,
    (seventhCoreMultipliers.drop 4).take 2,
    (seventhCoreMultipliers.drop 6).take 2,
    (seventhCoreMultipliers.drop 8).take 1,
    (seventhCoreMultipliers.drop 9).take 2,
    (seventhCoreMultipliers.drop 11).take 2,
    (seventhCoreMultipliers.drop 13).take 4,
    (seventhCoreMultipliers.drop 17).take 4,
    (seventhCoreMultipliers.drop 21).take 4,
    (seventhCoreMultipliers.drop 25).take 4,
    (seventhCoreMultipliers.drop 29).take 5,
    (seventhCoreMultipliers.drop 34).take 4,
    (seventhCoreMultipliers.drop 38).take 4,
    (seventhCoreMultipliers.drop 42).take 5,
    (seventhCoreMultipliers.drop 47).take 7,
    (seventhCoreMultipliers.drop 54).take 10,
    (seventhCoreMultipliers.drop 64).take 13,
    (seventhCoreMultipliers.drop 77).take 20,
    (seventhCoreMultipliers.drop 97).take 8,
    (seventhCoreMultipliers.drop 105).take 20,
    (seventhCoreMultipliers.drop 125).take 20,
    (seventhCoreMultipliers.drop 145).take 20,
    seventhCoreMultipliers.drop 165 ]

private theorem near_seventh_core_rows_check :
    nearSeventhCoreRowsCheck seventhCoreMultipliers = true := by
  apply near_seventh_core_check_of_chunks (chunks := coreChunks)
  · decide +kernel
  · simp only [coreChunks, List.all_cons,
      near_seventh_core_chunk_1_check, near_seventh_core_chunk_2_check,
      near_seventh_core_chunk_3_check, near_seventh_core_chunk_4_check,
      near_seventh_core_chunk_5_check, near_seventh_core_chunk_6_check,
      near_seventh_core_chunk_7_check, near_seventh_core_chunk_8_check,
      near_seventh_core_chunk_9_check, near_seventh_core_chunk_10_check,
      near_seventh_core_chunk_11_check, near_seventh_core_chunk_12_check,
      near_seventh_core_chunk_13_check, near_seventh_core_chunk_14_check,
      near_seventh_core_chunk_15_check, near_seventh_core_chunk_16_check,
      near_seventh_core_chunk_17_check, near_seventh_core_chunk_18_check,
      near_seventh_core_chunk_19_check, near_seventh_core_chunk_20_check,
      near_seventh_core_chunk_21_check, near_seventh_core_chunk_22_check,
      near_seventh_core_chunk_23_check, near_seventh_core_chunk_24_check,
      near_seventh_core_chunk_25_check,
      List.all_nil, Bool.and_self]

/-- Every prime supported entirely by the near core in the seventh
exterior window belongs to the seventh-prime list. -/
theorem near_seventh_core_candidate_mem {b c v a j : ℕ} {F : Finset ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hvPrime : v.Prime) (hvLo : 58922351164924629223 ≤ v)
    (hvHi : v < 1191 * 10 ^ 27) (ha : 1 ≤ a) (hj : j ≤ 28)
    (hF : F ⊆ availableFactors b c) (hCard : F.card ≤ 3)
    (hShape : v + 1 = 2 ^ a * 11 ^ j * ∏ d ∈ F, d) : v ∈ nearSevenPrimeList := by
  let M := ∏ d ∈ F, d
  have hTwo : 2 ≤ (2 : ℕ) ^ a := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) ha
  have hProductFit : 2 * M ≤ 1191 * 10 ^ 27 := calc
    _ ≤ 2 ^ a * 11 ^ j * M := Nat.mul_le_mul_right M
      (hTwo.trans (Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))))
    _ = v + 1 := hShape.symm
    _ ≤ _ := Nat.succ_le_of_lt hvHi
  have hM : M ∈ seventhCoreMultipliers := core_product_covered hb hc hF hCard hProductFit
  have hRow := List.all_eq_true.mp near_seventh_core_rows_check M hM
  have hv : v ∈ nearPrimeShapeCandidates (1191 * 10 ^ 27) 28 M :=
    near_prime_shape_candidate_mem hvPrime hvLo hvHi le_rfl ha hj hShape
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hRow v hv)

#print axioms near_seventh_core_candidate_mem

end OMA.Erdos1052Z11NearSeventhCorePrimeCatalog
