import Erdos1052Z11NearSixthCorePrimeCatalogPart1
import Erdos1052Z11NearSixthCorePrimeCatalogPart2
import Erdos1052Z11NearSixthCorePrimeCatalogPart3
import Erdos1052Z11NearSixthCorePrimeCatalogPart4
import Erdos1052Z11NearSixthCorePrimeCatalogPart5
import Erdos1052Z11NearSixthCorePrimeCatalogPart6
import Erdos1052Z11NearGroupedSixthMultiplierData

namespace OMA.Erdos1052Z11NearSixthCorePrimeCatalog

open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator
  (farPrimeShapeCandidates far_prime_shape_candidate_mem)
open OMA.Erdos1052Z11NearSixCatalogData
  (sixthCoreMultiplierList nearSixPrimeTree nearSixPrimeList)
open OMA.Erdos1052Z11NearGroupedSixthMultiplierData (nearGroupedSixthCoreMultiplierList)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11DivisorsAfter2179742219647188991 (closePrimes)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 16000
set_option maxHeartbeats 0

private def coreChunks : List (List ℕ) :=
  [ sixthCoreMultiplierList.take 2,
    (sixthCoreMultiplierList.drop 2).take 1,
    (sixthCoreMultiplierList.drop 3).take 2,
    (sixthCoreMultiplierList.drop 5).take 2,
    (sixthCoreMultiplierList.drop 7).take 2,
    (sixthCoreMultiplierList.drop 9).take 2,
    (sixthCoreMultiplierList.drop 11).take 3,
    (sixthCoreMultiplierList.drop 14).take 5,
    (sixthCoreMultiplierList.drop 19).take 5,
    (sixthCoreMultiplierList.drop 24).take 5,
    (sixthCoreMultiplierList.drop 29).take 6,
    (sixthCoreMultiplierList.drop 35).take 5,
    (sixthCoreMultiplierList.drop 40).take 6,
    (sixthCoreMultiplierList.drop 46).take 9,
    (sixthCoreMultiplierList.drop 55).take 14,
    (sixthCoreMultiplierList.drop 69).take 20,
    (sixthCoreMultiplierList.drop 89).take 14,
    (sixthCoreMultiplierList.drop 103).take 20,
    sixthCoreMultiplierList.drop 123 ]

private theorem near_sixth_core_rows_check :
    nearSixthCoreRowsCheck sixthCoreMultiplierList = true := by
  apply near_sixth_core_check_of_chunks (chunks := coreChunks)
  · decide +kernel
  · simp only [coreChunks, List.all_cons,
      near_sixth_core_chunk_1_check, near_sixth_core_chunk_2_check,
      near_sixth_core_chunk_3_check, near_sixth_core_chunk_4_check,
      near_sixth_core_chunk_5_check, near_sixth_core_chunk_6_check,
      near_sixth_core_chunk_7_check, near_sixth_core_chunk_8_check,
      near_sixth_core_chunk_9_check, near_sixth_core_chunk_10_check,
      near_sixth_core_chunk_11_check, near_sixth_core_chunk_12_check,
      near_sixth_core_chunk_13_check, near_sixth_core_chunk_14_check,
      near_sixth_core_chunk_15_check, near_sixth_core_chunk_16_check,
      near_sixth_core_chunk_17_check, near_sixth_core_chunk_18_check,
      near_sixth_core_chunk_19_check,
      List.all_nil, Bool.and_self]

private theorem near_sixth_multiplier_mem_union {b c M : ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (hM : M ∈ nearGroupedSixthCoreMultiplierList b c) :
    M ∈ sixthCoreMultiplierList := by
  have hChecked : ∀ b ∈ partners, ∀ c ∈ closePrimes,
      ∀ M ∈ nearGroupedSixthCoreMultiplierList b c, M ∈ sixthCoreMultiplierList := by
    decide +kernel
  exact hChecked b hb c hc M hM

/-- Every prime supported entirely by the near core in the sixth exterior
window belongs to the sixth-prime list. -/
theorem near_sixth_core_candidate_mem {b c u a j M : ℕ} (hb : b ∈ partners)
    (hc : c ∈ closePrimes) (huPrime : u.Prime) (huLo : 58922351164924629223 ≤ u)
    (huHi : u < 10 ^ 29) (ha : 1 ≤ a) (hj : j ≤ 27)
    (hM : M ∈ nearGroupedSixthCoreMultiplierList b c)
    (hShape : u + 1 = 2 ^ a * 11 ^ j * M) : u ∈ nearSixPrimeList := by
  apply CoreTree.mem_of_contains
  have hRow := List.all_eq_true.mp near_sixth_core_rows_check M
    (near_sixth_multiplier_mem_union hb hc hM)
  have hu : u ∈ farPrimeShapeCandidates (10 ^ 29) 27 M :=
    far_prime_shape_candidate_mem huPrime huLo huHi (by decide +kernel) ha hj hShape
  exact List.all_eq_true.mp hRow u hu

#print axioms near_sixth_core_candidate_mem

end OMA.Erdos1052Z11NearSixthCorePrimeCatalog
