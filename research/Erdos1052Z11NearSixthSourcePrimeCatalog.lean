import Erdos1052Z11NearSixthSourcePrimeCatalogBlock1
import Erdos1052Z11NearSixthSourcePrimeCatalogBlock2
import Erdos1052Z11NearSixthSourcePrimeCatalogBlock3
import Erdos1052Z11NearSixthSourcePrimeCatalogBlock4
import Erdos1052Z11NearSixthSourcePrimeCatalogBlock5
import Erdos1052Z11NearSixthSourcePrimeCatalogBlock6
import Erdos1052Z11NearSixthSourcePrimeCatalogBlock7
import Erdos1052Z11NearSixthSourcePrimeCatalogBlock8
import Erdos1052Z11NearSixthSourcePrimeCatalogBlock9

namespace OMA.Erdos1052Z11NearSixthSourcePrimeCatalog

open OMA.Erdos1052Z11NearSixCatalogData
  (nearFivePrimeList nearFivePrimeTree near_five_prime_tree_valid nearSixPrimeList
    near_six_prime_catalog_lengths)
open OMA.Erdos1052Z11NearSixthSourcePrimeCatalogRows
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (far_prime_shape_candidate_mem)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem all_sources_checked {i : ℕ} (hi : i < 396) : rowCheck i = true := by
  by_cases hi0 : i < 7
  · exact row_check_of_block rows_000_checked (by omega) hi0
  by_cases hi7 : i < 13
  · exact row_check_of_block rows_007_checked (by omega) hi7
  by_cases hi13 : i < 21
  · exact row_check_of_block rows_013_checked (by omega) hi13
  by_cases hi21 : i < 29
  · exact row_check_of_block rows_021_checked (by omega) hi21
  by_cases hi29 : i < 38
  · exact row_check_of_block rows_029_checked (by omega) hi29
  by_cases hi38 : i < 47
  · exact row_check_of_block rows_038_checked (by omega) hi38
  by_cases hi47 : i < 57
  · exact row_check_of_block rows_047_checked (by omega) hi47
  by_cases hi57 : i < 70
  · exact row_check_of_block rows_057_checked (by omega) hi57
  by_cases hi70 : i < 83
  · exact row_check_of_block rows_070_checked (by omega) hi70
  by_cases hi83 : i < 98
  · exact row_check_of_block rows_083_checked (by omega) hi83
  by_cases hi98 : i < 116
  · exact row_check_of_block rows_098_checked (by omega) hi98
  by_cases hi116 : i < 138
  · exact row_check_of_block rows_116_checked (by omega) hi116
  by_cases hi138 : i < 163
  · exact row_check_of_block rows_138_checked (by omega) hi138
  by_cases hi163 : i < 197
  · exact row_check_of_block rows_163_checked (by omega) hi163
  by_cases hi197 : i < 241
  · exact row_check_of_block rows_197_checked (by omega) hi197
  by_cases hi241 : i < 300
  · exact row_check_of_block rows_241_checked (by omega) hi241
  exact row_check_of_block rows_300_checked (by omega) hi

/-- A sixth exterior prime with a single earlier source occurs in the common catalog. -/
theorem near_sixth_source_candidate_mem {u d a j : ℕ}
    (huPrime : u.Prime) (huLo : 58922351164924629223 ≤ u) (huHi : u < 10 ^ 29)
    (hd : d ∈ nearFivePrimeList) (ha : 1 ≤ a) (hj : j ≤ 8)
    (hShape : u + 1 = 2 ^ a * 11 ^ j * d) :
    u ∈ nearSixPrimeList := by
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hd
  have hiBound : i < 396 := by simpa only [near_six_prime_catalog_lengths.1] using hi
  have hiKey : nearFivePrimeTree.atIndex i = some d := by
    rw [CoreTree.at_index_eq_get near_five_prime_tree_valid i]
    change nearFivePrimeList[i]? = some d
    rw [List.getElem?_eq_getElem hi, hAt]
  have hRow := all_sources_checked hiBound
  rw [rowCheck, hiKey] at hRow
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hRow u
    (far_prime_shape_candidate_mem huPrime huLo huHi (by decide +kernel) ha hj hShape))

#print axioms near_sixth_source_candidate_mem

end OMA.Erdos1052Z11NearSixthSourcePrimeCatalog
