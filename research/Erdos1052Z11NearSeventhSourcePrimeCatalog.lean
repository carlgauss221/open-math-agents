import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock1
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock2
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock3
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock4
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock5
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock6
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock7
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock8
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock9
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock10
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock11
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock12
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock13
import Erdos1052Z11NearSeventhSourcePrimeCatalogBlock14

namespace OMA.Erdos1052Z11NearSeventhSourcePrimeCatalog

open OMA.Erdos1052Z11NearSixCatalogData
  (nearSixPrimeList nearSixPrimeTree near_six_prime_tree_valid near_six_prime_catalog_lengths)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeList)
open OMA.Erdos1052Z11NearSeventhSourcePrimeCatalogRows
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator (near_prime_shape_candidate_mem)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem all_sources_checked {i : ℕ} (hi : i < 693) : rowCheck i = true := by
  by_cases hi0 : i < 6
  · exact row_check_of_block rows_000_checked (by omega) hi0
  by_cases hi6 : i < 11
  · exact row_check_of_block rows_006_checked (by omega) hi6
  by_cases hi11 : i < 17
  · exact row_check_of_block rows_011_checked (by omega) hi11
  by_cases hi17 : i < 23
  · exact row_check_of_block rows_017_checked (by omega) hi17
  by_cases hi23 : i < 30
  · exact row_check_of_block rows_023_checked (by omega) hi23
  by_cases hi30 : i < 36
  · exact row_check_of_block rows_030_checked (by omega) hi30
  by_cases hi36 : i < 43
  · exact row_check_of_block rows_036_checked (by omega) hi36
  by_cases hi43 : i < 50
  · exact row_check_of_block rows_043_checked (by omega) hi43
  by_cases hi50 : i < 58
  · exact row_check_of_block rows_050_checked (by omega) hi50
  by_cases hi58 : i < 67
  · exact row_check_of_block rows_058_checked (by omega) hi58
  by_cases hi67 : i < 76
  · exact row_check_of_block rows_067_checked (by omega) hi67
  by_cases hi76 : i < 85
  · exact row_check_of_block rows_076_checked (by omega) hi76
  by_cases hi85 : i < 96
  · exact row_check_of_block rows_085_checked (by omega) hi85
  by_cases hi96 : i < 107
  · exact row_check_of_block rows_096_checked (by omega) hi96
  by_cases hi107 : i < 120
  · exact row_check_of_block rows_107_checked (by omega) hi107
  by_cases hi120 : i < 135
  · exact row_check_of_block rows_120_checked (by omega) hi120
  by_cases hi135 : i < 151
  · exact row_check_of_block rows_135_checked (by omega) hi135
  by_cases hi151 : i < 170
  · exact row_check_of_block rows_151_checked (by omega) hi151
  by_cases hi170 : i < 190
  · exact row_check_of_block rows_170_checked (by omega) hi170
  by_cases hi190 : i < 213
  · exact row_check_of_block rows_190_checked (by omega) hi190
  by_cases hi213 : i < 239
  · exact row_check_of_block rows_213_checked (by omega) hi213
  by_cases hi239 : i < 268
  · exact row_check_of_block rows_239_checked (by omega) hi239
  by_cases hi268 : i < 301
  · exact row_check_of_block rows_268_checked (by omega) hi268
  by_cases hi301 : i < 346
  · exact row_check_of_block rows_301_checked (by omega) hi301
  by_cases hi346 : i < 397
  · exact row_check_of_block rows_346_checked (by omega) hi346
  by_cases hi397 : i < 475
  · exact row_check_of_block rows_397_checked (by omega) hi397
  by_cases hi475 : i < 628
  · exact row_check_of_block rows_475_checked (by omega) hi475
  exact row_check_of_block rows_628_checked (by omega) hi

/-- A seventh exterior prime with a single earlier source occurs in the common catalog. -/
theorem near_seventh_source_candidate_mem {v d a j : ℕ}
    (hvPrime : v.Prime) (hvLo : 58922351164924629223 ≤ v) (hvHi : v < 1191 * 10 ^ 27)
    (hd : d ∈ nearSixPrimeList) (ha : 1 ≤ a) (hj : j ≤ 9)
    (hShape : v + 1 = 2 ^ a * 11 ^ j * d) :
    v ∈ nearSevenPrimeList := by
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hd
  have hiBound : i < 693 := by simpa only [near_six_prime_catalog_lengths.2] using hi
  have hiKey : nearSixPrimeTree.atIndex i = some d := by
    rw [CoreTree.at_index_eq_get near_six_prime_tree_valid i]
    change nearSixPrimeList[i]? = some d
    rw [List.getElem?_eq_getElem hi, hAt]
  have hRow := all_sources_checked hiBound
  rw [rowCheck, hiKey] at hRow
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hRow v
    (near_prime_shape_candidate_mem hvPrime hvLo hvHi (Nat.le_refl _) ha hj hShape))

#print axioms near_seventh_source_candidate_mem

end OMA.Erdos1052Z11NearSeventhSourcePrimeCatalog
