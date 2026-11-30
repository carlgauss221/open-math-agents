import Erdos1052Z11FarEighthCoreChecksPart1
import Erdos1052Z11FarEighthCoreChecksPart2
import Erdos1052Z11FarEighthCoreChecksPart3
import Erdos1052Z11FarEighthCoreChecksPart4
import Erdos1052Z11FarEighthCoreChecksPart5
import Erdos1052Z11FarEighthCoreChecksPart6
import Erdos1052Z11FarEighthCoreChecksPart7
import Erdos1052Z11FarEighthCoreChecksPart8

namespace OMA.Erdos1052Z11FarEighthPrimeCatalog

open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarNineCatalogData
  (farEighthPrimeTree farEighthPrimeList farNineCoreMultiplierList)
open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (farPrimeShapeCandidates)

set_option maxRecDepth 20000
set_option maxHeartbeats 12000000

private def eighthCoreChunks : List (List ℕ) :=
  [farNineCoreMultiplierList.take 1,
    (farNineCoreMultiplierList.drop 1).take 2,
    (farNineCoreMultiplierList.drop 3).take 2,
    (farNineCoreMultiplierList.drop 5).take 2,
    (farNineCoreMultiplierList.drop 7).take 2,
    (farNineCoreMultiplierList.drop 9).take 2,
    (farNineCoreMultiplierList.drop 11).take 3,
    (farNineCoreMultiplierList.drop 14).take 5,
    (farNineCoreMultiplierList.drop 19).take 5,
    (farNineCoreMultiplierList.drop 24).take 6,
    (farNineCoreMultiplierList.drop 30).take 6,
    (farNineCoreMultiplierList.drop 36).take 6,
    (farNineCoreMultiplierList.drop 42).take 8,
    (farNineCoreMultiplierList.drop 50).take 14,
    (farNineCoreMultiplierList.drop 64).take 20,
    (farNineCoreMultiplierList.drop 84).take 20,
    (farNineCoreMultiplierList.drop 104).take 20,
    farNineCoreMultiplierList.drop 124]

private theorem eighth_core_rows_checked :
    farEighthCoreRowsCheck farNineCoreMultiplierList = true := by
  apply far_eighth_core_rows_of_chunks (chunks := eighthCoreChunks)
  · decide +kernel
  · simp only [eighthCoreChunks, List.all_cons, far_eighth_core_chunk_00_checked, far_eighth_core_chunk_01_checked, far_eighth_core_chunk_02_checked,
      far_eighth_core_chunk_03_checked, far_eighth_core_chunk_04_checked, far_eighth_core_chunk_05_checked,
      far_eighth_core_chunk_06_checked, far_eighth_core_chunk_07_checked, far_eighth_core_chunk_08_checked,
      far_eighth_core_chunk_09_checked, far_eighth_core_chunk_10_checked, far_eighth_core_chunk_11_checked,
      far_eighth_core_chunk_12_checked, far_eighth_core_chunk_13_checked, far_eighth_core_chunk_14_checked,
      far_eighth_core_chunk_15_checked, far_eighth_core_chunk_16_checked, far_eighth_core_chunk_17_checked,
      List.all_nil, Bool.and_self]

/-- Every generated core-supported eighth exterior candidate occurs in the tree. -/
theorem far_eighth_core_generated_mem {M w : ℕ} (hM : M ∈ farNineCoreMultiplierList)
    (hw : w ∈ farPrimeShapeCandidates (11 * 10 ^ 27) 26 M) : w ∈ farEighthPrimeList := by
  have hCovered := List.all_eq_true.mp eighth_core_rows_checked M hM
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hCovered w hw)

end OMA.Erdos1052Z11FarEighthPrimeCatalog
