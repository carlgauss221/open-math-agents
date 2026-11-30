import Erdos1052Z11FarNinthCorePrimeCatalogPart1
import Erdos1052Z11FarNinthCorePrimeCatalogPart2
import Erdos1052Z11FarNinthCorePrimeCatalogPart3
import Erdos1052Z11FarNinthCorePrimeCatalogPart4
import Erdos1052Z11FarNinthCorePrimeCatalogPart5
import Erdos1052Z11FarNinthCorePrimeCatalogPart6
import Erdos1052Z11FarNinthCorePrimeCatalogPart7
import Erdos1052Z11FarNinthCorePrimeCatalogPart8
import Erdos1052Z11FarNinthCorePrimeCatalogPart9
import Erdos1052Z11FarEighthCatalogBase

namespace OMA.Erdos1052Z11FarNinthCorePrimeCatalog

open OMA.Erdos1052Z11FarEighthPrimeCatalog (far_late_multiplier_mem_union)
open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator
  (farPrimeShapeCandidates far_prime_shape_candidate_mem)
open OMA.Erdos1052Z11FarNineCatalogData
  (farNineCoreMultiplierList farNinePrimeTree farNinePrimeList farEighthPrimeList)
open OMA.Erdos1052Z11FarLateMultiplierData (farLateCoreMultiplierList)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)

set_option maxRecDepth 20000
set_option maxHeartbeats 0
set_option exponentiation.threshold 1024

private def coreChunks : List (List ℕ) :=
  [ farNineCoreMultiplierList.take 1,
    (farNineCoreMultiplierList.drop 1).take 2,
    (farNineCoreMultiplierList.drop 3).take 2,
    (farNineCoreMultiplierList.drop 5).take 2,
    (farNineCoreMultiplierList.drop 7).take 2,
    (farNineCoreMultiplierList.drop 9).take 2,
    (farNineCoreMultiplierList.drop 11).take 3,
    (farNineCoreMultiplierList.drop 14).take 5,
    (farNineCoreMultiplierList.drop 19).take 5,
    (farNineCoreMultiplierList.drop 24).take 5,
    (farNineCoreMultiplierList.drop 29).take 5,
    (farNineCoreMultiplierList.drop 34).take 5,
    (farNineCoreMultiplierList.drop 39).take 6,
    (farNineCoreMultiplierList.drop 45).take 9,
    (farNineCoreMultiplierList.drop 54).take 12,
    (farNineCoreMultiplierList.drop 66).take 20,
    (farNineCoreMultiplierList.drop 86).take 6,
    (farNineCoreMultiplierList.drop 92).take 20,
    (farNineCoreMultiplierList.drop 112).take 20,
    farNineCoreMultiplierList.drop 132 ]

private theorem far_ninth_core_rows_check : farNinthCoreRowsCheck farNineCoreMultiplierList = true := by
  apply far_ninth_core_check_of_chunks (chunks := coreChunks)
  · decide +kernel
  · simp only [coreChunks, List.all_cons, far_ninth_core_chunk_1_check, far_ninth_core_chunk_2_check, far_ninth_core_chunk_3_check,
      far_ninth_core_chunk_4_check, far_ninth_core_chunk_5_check, far_ninth_core_chunk_6_check,
      far_ninth_core_chunk_7_check, far_ninth_core_chunk_8_check, far_ninth_core_chunk_9_check,
      far_ninth_core_chunk_10_check, far_ninth_core_chunk_11_check, far_ninth_core_chunk_12_check,
      far_ninth_core_chunk_13_check, far_ninth_core_chunk_14_check, far_ninth_core_chunk_15_check,
      far_ninth_core_chunk_16_check, far_ninth_core_chunk_17_check, far_ninth_core_chunk_18_check,
      far_ninth_core_chunk_19_check, far_ninth_core_chunk_20_check,
      List.all_nil, Bool.and_self]

/-- Every prime with a core-only successor shape in the ninth window
belongs to the ninth-prime list. -/
theorem far_ninth_core_candidate_mem {b x a j M : ℕ} (hb : b ∈ partners)
    (hxPrime : x.Prime) (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 18 * 10 ^ 28)
    (ha : 1 ≤ a) (hj : j ≤ 27) (hM : M ∈ farLateCoreMultiplierList b)
    (hShape : x + 1 = 2 ^ a * 11 ^ j * M) : x ∈ farNinePrimeList := by
  apply CoreTree.mem_of_contains
  have hRow := List.all_eq_true.mp far_ninth_core_rows_check M (far_late_multiplier_mem_union hb hM)
  have hx : x ∈ farPrimeShapeCandidates (18 * 10 ^ 28) 27 M :=
    far_prime_shape_candidate_mem hxPrime hxLo hxHi le_rfl ha hj hShape
  exact List.all_eq_true.mp hRow x hx

private theorem far_ninth_mixed_rows_check :
    farEighthPrimeList.all (fun d =>
      (farPrimeShapeCandidates (18 * 10 ^ 28) 0 (d * 907039141)).all farNinePrimeTree.contains) =
      true := by
  decide +kernel

/-- The mixed successor shape using a pure-core factor 907039141 and
one earlier prime is covered by the same ninth-prime list. -/
theorem far_ninth_mixed_candidate_mem {x d : ℕ} (hxPrime : x.Prime)
    (hxLo : 58922351164924629223 ≤ x) (hxHi : x < 18 * 10 ^ 28)
    (hd : d ∈ farEighthPrimeList) (hShape : x + 1 = 2 * d * 907039141) :
    x ∈ farNinePrimeList := by
  apply CoreTree.mem_of_contains
  have hShape' : x + 1 = 2 ^ 1 * 11 ^ 0 * (d * 907039141) := by
    simpa only [Nat.pow_one, Nat.pow_zero, Nat.mul_one, Nat.mul_assoc] using hShape
  have hx : x ∈ farPrimeShapeCandidates (18 * 10 ^ 28) 0 (d * 907039141) :=
    far_prime_shape_candidate_mem hxPrime hxLo hxHi le_rfl (by decide) (by decide) hShape'
  exact List.all_eq_true.mp (List.all_eq_true.mp far_ninth_mixed_rows_check d hd) x hx

#print axioms far_ninth_core_candidate_mem
#print axioms far_ninth_mixed_candidate_mem

end OMA.Erdos1052Z11FarNinthCorePrimeCatalog
