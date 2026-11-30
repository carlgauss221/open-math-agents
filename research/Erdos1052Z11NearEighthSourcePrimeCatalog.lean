import Erdos1052Z11NearEighthSourcePrimeCatalogBlock1
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock2
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock3
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock4
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock5
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock6
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock7
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock8
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock9
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock10
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock11
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock12
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock13
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock14
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock15
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock16
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock17
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock18
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock19
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock20
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock21
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock22
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock23
import Erdos1052Z11NearEighthSourcePrimeCatalogBlock24

namespace OMA.Erdos1052Z11NearEighthSourcePrimeCatalog

open OMA.Erdos1052Z11NearSevenCatalogData
  (nearSevenPrimeList nearSevenPrimeTree near_seven_prime_tree_valid near_seven_prime_catalog_length)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeList)
open OMA.Erdos1052Z11NearEighthSourcePrimeCatalogRows
open OMA.Erdos1052Z11NearExactTenSeedCore (CoreTree)
open OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator (near_prime_shape_candidate_mem_with_bits)

set_option maxRecDepth 12000
set_option maxHeartbeats 8000000

private theorem all_sources_checked {i : ℕ} (hi : i < 972) : rowCheck i = true := by
  by_cases hi0 : i < 4
  · exact row_check_of_block rows_000_checked (by omega) hi0
  by_cases hi4 : i < 8
  · exact row_check_of_block rows_004_checked (by omega) hi4
  by_cases hi8 : i < 11
  · exact row_check_of_block rows_008_checked (by omega) hi8
  by_cases hi11 : i < 15
  · exact row_check_of_block rows_011_checked (by omega) hi11
  by_cases hi15 : i < 20
  · exact row_check_of_block rows_015_checked (by omega) hi15
  by_cases hi20 : i < 24
  · exact row_check_of_block rows_020_checked (by omega) hi20
  by_cases hi24 : i < 28
  · exact row_check_of_block rows_024_checked (by omega) hi24
  by_cases hi28 : i < 33
  · exact row_check_of_block rows_028_checked (by omega) hi28
  by_cases hi33 : i < 38
  · exact row_check_of_block rows_033_checked (by omega) hi33
  by_cases hi38 : i < 44
  · exact row_check_of_block rows_038_checked (by omega) hi38
  by_cases hi44 : i < 49
  · exact row_check_of_block rows_044_checked (by omega) hi44
  by_cases hi49 : i < 54
  · exact row_check_of_block rows_049_checked (by omega) hi49
  by_cases hi54 : i < 60
  · exact row_check_of_block rows_054_checked (by omega) hi54
  by_cases hi60 : i < 66
  · exact row_check_of_block rows_060_checked (by omega) hi60
  by_cases hi66 : i < 73
  · exact row_check_of_block rows_066_checked (by omega) hi66
  by_cases hi73 : i < 78
  · exact row_check_of_block rows_073_checked (by omega) hi73
  by_cases hi78 : i < 85
  · exact row_check_of_block rows_078_checked (by omega) hi78
  by_cases hi85 : i < 93
  · exact row_check_of_block rows_085_checked (by omega) hi85
  by_cases hi93 : i < 100
  · exact row_check_of_block rows_093_checked (by omega) hi93
  by_cases hi100 : i < 108
  · exact row_check_of_block rows_100_checked (by omega) hi100
  by_cases hi108 : i < 116
  · exact row_check_of_block rows_108_checked (by omega) hi108
  by_cases hi116 : i < 125
  · exact row_check_of_block rows_116_checked (by omega) hi116
  by_cases hi125 : i < 135
  · exact row_check_of_block rows_125_checked (by omega) hi125
  by_cases hi135 : i < 144
  · exact row_check_of_block rows_135_checked (by omega) hi135
  by_cases hi144 : i < 155
  · exact row_check_of_block rows_144_checked (by omega) hi144
  by_cases hi155 : i < 167
  · exact row_check_of_block rows_155_checked (by omega) hi155
  by_cases hi167 : i < 178
  · exact row_check_of_block rows_167_checked (by omega) hi167
  by_cases hi178 : i < 192
  · exact row_check_of_block rows_178_checked (by omega) hi178
  by_cases hi192 : i < 207
  · exact row_check_of_block rows_192_checked (by omega) hi192
  by_cases hi207 : i < 221
  · exact row_check_of_block rows_207_checked (by omega) hi207
  by_cases hi221 : i < 236
  · exact row_check_of_block rows_221_checked (by omega) hi221
  by_cases hi236 : i < 253
  · exact row_check_of_block rows_236_checked (by omega) hi236
  by_cases hi253 : i < 272
  · exact row_check_of_block rows_253_checked (by omega) hi253
  by_cases hi272 : i < 290
  · exact row_check_of_block rows_272_checked (by omega) hi272
  by_cases hi290 : i < 310
  · exact row_check_of_block rows_290_checked (by omega) hi290
  by_cases hi310 : i < 333
  · exact row_check_of_block rows_310_checked (by omega) hi310
  by_cases hi333 : i < 357
  · exact row_check_of_block rows_333_checked (by omega) hi333
  by_cases hi357 : i < 382
  · exact row_check_of_block rows_357_checked (by omega) hi357
  by_cases hi382 : i < 412
  · exact row_check_of_block rows_382_checked (by omega) hi382
  by_cases hi412 : i < 444
  · exact row_check_of_block rows_412_checked (by omega) hi412
  by_cases hi444 : i < 480
  · exact row_check_of_block rows_444_checked (by omega) hi444
  by_cases hi480 : i < 519
  · exact row_check_of_block rows_480_checked (by omega) hi480
  by_cases hi519 : i < 565
  · exact row_check_of_block rows_519_checked (by omega) hi519
  by_cases hi565 : i < 620
  · exact row_check_of_block rows_565_checked (by omega) hi565
  by_cases hi620 : i < 690
  · exact row_check_of_block rows_620_checked (by omega) hi620
  by_cases hi690 : i < 773
  · exact row_check_of_block rows_690_checked (by omega) hi690
  by_cases hi773 : i < 921
  · exact row_check_of_block rows_773_checked (by omega) hi773
  exact row_check_of_block rows_921_checked (by omega) hi

/-- An eighth exterior prime with a single earlier source occurs in the common catalog. -/
theorem near_eighth_source_candidate_mem {w d a j : ℕ}
    (hwPrime : w.Prime) (hwLo : 58922351164924629223 ≤ w) (hwHi : w < 301 * 10 ^ 29)
    (hd : d ∈ nearSevenPrimeList) (ha : 1 ≤ a) (hj : j ≤ 11)
    (hShape : w + 1 = 2 ^ a * 11 ^ j * d) :
    w ∈ nearEightPrimeList := by
  obtain ⟨i, hi, hAt⟩ := List.mem_iff_getElem.mp hd
  have hiBound : i < 972 := by simpa only [near_seven_prime_catalog_length] using hi
  have hiKey : nearSevenPrimeTree.atIndex i = some d := by
    rw [CoreTree.at_index_eq_get near_seven_prime_tree_valid i]
    change nearSevenPrimeList[i]? = some d
    rw [List.getElem?_eq_getElem hi, hAt]
  have hRow := all_sources_checked hiBound
  rw [rowCheck, hiKey] at hRow
  exact CoreTree.mem_of_contains (List.all_eq_true.mp hRow w
    (near_prime_shape_candidate_mem_with_bits hwPrime hwLo hwHi (by decide +kernel) ha hj hShape))

#print axioms near_eighth_source_candidate_mem

end OMA.Erdos1052Z11NearEighthSourcePrimeCatalog
