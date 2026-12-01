import Erdos1052Z11FarShortElevenSharedCatalogRows000
import Erdos1052Z11FarShortElevenSharedCatalogRows001
import Erdos1052Z11FarShortElevenSharedCatalogRows002
import Erdos1052Z11FarShortElevenSharedCatalogRows003
import Erdos1052Z11FarShortElevenSharedCatalogRows004
import Erdos1052Z11FarShortElevenSharedCatalogRows005
import Erdos1052Z11FarShortElevenSharedCatalogRows006
import Erdos1052Z11FarShortElevenSharedCatalogRows007
import Erdos1052Z11FarShortElevenSharedCatalogRows008
import Erdos1052Z11FarShortElevenSharedCatalogRows009
import Erdos1052Z11FarShortElevenSharedCatalogRows010
import Erdos1052Z11FarShortElevenSharedCatalogRows011
import Erdos1052Z11FarShortElevenSharedCatalogRows012
import Erdos1052Z11FarShortElevenSharedCatalogRows013
import Erdos1052Z11FarShortElevenSharedCatalogRows014
import Erdos1052Z11FarShortElevenSharedCatalogRows015
import Erdos1052Z11FarShortElevenSharedCatalogRows016
import Erdos1052Z11FarShortElevenSharedCatalogRows017
import Erdos1052Z11FarShortElevenSharedCatalogRows018
import Erdos1052Z11FarShortElevenSharedCatalogRows019
import Erdos1052Z11FarShortElevenSharedCatalogRows020
import Erdos1052Z11FarShortElevenSharedCatalogRows021
import Erdos1052Z11FarShortElevenSharedCatalogRows022
import Erdos1052Z11FarShortElevenSharedCatalogRows023
import Erdos1052Z11FarShortElevenSharedCatalogRows024
import Erdos1052Z11FarShortElevenSharedCatalogRows025
import Erdos1052Z11FarShortElevenSharedCatalogRows026
import Erdos1052Z11FarShortElevenSharedCatalogRows027
import Erdos1052Z11FarShortElevenSharedCatalogRows028
import Erdos1052Z11FarShortElevenSharedCatalogRows029
import Erdos1052Z11FarShortElevenSharedCatalogRows030
import Erdos1052Z11FarShortElevenSharedCatalogRows031
import Erdos1052Z11FarShortElevenSharedCatalogRows032
import Erdos1052Z11FarShortElevenSharedCatalogRows033
import Erdos1052Z11FarShortElevenSharedCatalogRows034
import Erdos1052Z11FarShortElevenSharedCatalogRows035
import Erdos1052Z11FarShortElevenSharedCatalogRows036
import Erdos1052Z11FarShortElevenSharedCatalogRows037
import Erdos1052Z11FarShortElevenSharedCatalogRows038
import Erdos1052Z11FarShortElevenSharedCatalogRows039
import Erdos1052Z11FarShortElevenSharedCatalogRows040
import Erdos1052Z11FarShortElevenSharedCatalogRows041
import Erdos1052Z11FarShortElevenSharedCatalogRows042
import Erdos1052Z11FarShortElevenSharedCatalogRows043
import Erdos1052Z11FarShortElevenSharedCatalogRows044
import Erdos1052Z11FarShortElevenSharedCatalogRows045
import Erdos1052Z11FarShortElevenSharedCatalogRows046
import Erdos1052Z11FarShortElevenSharedCatalogRows047
import Erdos1052Z11FarShortElevenSlices

namespace OMA.Erdos1052Z11FarShortElevenPrimeNested

open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_slice_append)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_late_prime_catalog_lengths)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private theorem shared_catalog_checked : sharedCatalogCheck farNinePrimeList = true := by
  have hChecked : sharedCatalogCheck ((farNinePrimeList.drop 0).take 737) = true := by
    unfold sharedCatalogCheck
    exact (all_slice_append (start := 0) (n := 2) (m := 735) shared_catalog_000
      (all_slice_append (start := 2) (n := 2) (m := 733) shared_catalog_001
      (all_slice_append (start := 4) (n := 3) (m := 730) shared_catalog_002
      (all_slice_append (start := 7) (n := 2) (m := 728) shared_catalog_003
      (all_slice_append (start := 9) (n := 2) (m := 726) shared_catalog_004
      (all_slice_append (start := 11) (n := 3) (m := 723) shared_catalog_005
      (all_slice_append (start := 14) (n := 3) (m := 720) shared_catalog_006
      (all_slice_append (start := 17) (n := 3) (m := 717) shared_catalog_007
      (all_slice_append (start := 20) (n := 3) (m := 714) shared_catalog_008
      (all_slice_append (start := 23) (n := 3) (m := 711) shared_catalog_009
      (all_slice_append (start := 26) (n := 4) (m := 707) shared_catalog_010
      (all_slice_append (start := 30) (n := 3) (m := 704) shared_catalog_011
      (all_slice_append (start := 33) (n := 4) (m := 700) shared_catalog_012
      (all_slice_append (start := 37) (n := 5) (m := 695) shared_catalog_013
      (all_slice_append (start := 42) (n := 4) (m := 691) shared_catalog_014
      (all_slice_append (start := 46) (n := 5) (m := 686) shared_catalog_015
      (all_slice_append (start := 51) (n := 5) (m := 681) shared_catalog_016
      (all_slice_append (start := 56) (n := 7) (m := 674) shared_catalog_017
      (all_slice_append (start := 63) (n := 6) (m := 668) shared_catalog_018
      (all_slice_append (start := 69) (n := 8) (m := 660) shared_catalog_019
      (all_slice_append (start := 77) (n := 8) (m := 652) shared_catalog_020
      (all_slice_append (start := 85) (n := 10) (m := 642) shared_catalog_021
      (all_slice_append (start := 95) (n := 10) (m := 632) shared_catalog_022
      (all_slice_append (start := 105) (n := 9) (m := 623) shared_catalog_023
      (all_slice_append (start := 114) (n := 11) (m := 612) shared_catalog_024
      (all_slice_append (start := 125) (n := 13) (m := 599) shared_catalog_025
      (all_slice_append (start := 138) (n := 13) (m := 586) shared_catalog_026
      (all_slice_append (start := 151) (n := 15) (m := 571) shared_catalog_027
      (all_slice_append (start := 166) (n := 15) (m := 556) shared_catalog_028
      (all_slice_append (start := 181) (n := 16) (m := 540) shared_catalog_029
      (all_slice_append (start := 197) (n := 17) (m := 523) shared_catalog_030
      (all_slice_append (start := 214) (n := 19) (m := 504) shared_catalog_031
      (all_slice_append (start := 233) (n := 20) (m := 484) shared_catalog_032
      (all_slice_append (start := 253) (n := 20) (m := 464) shared_catalog_033
      (all_slice_append (start := 273) (n := 22) (m := 442) shared_catalog_034
      (all_slice_append (start := 295) (n := 24) (m := 418) shared_catalog_035
      (all_slice_append (start := 319) (n := 25) (m := 393) shared_catalog_036
      (all_slice_append (start := 344) (n := 27) (m := 366) shared_catalog_037
      (all_slice_append (start := 371) (n := 29) (m := 337) shared_catalog_038
      (all_slice_append (start := 400) (n := 31) (m := 306) shared_catalog_039
      (all_slice_append (start := 431) (n := 33) (m := 273) shared_catalog_040
      (all_slice_append (start := 464) (n := 35) (m := 238) shared_catalog_041
      (all_slice_append (start := 499) (n := 37) (m := 201) shared_catalog_042
      (all_slice_append (start := 536) (n := 41) (m := 160) shared_catalog_043
      (all_slice_append (start := 577) (n := 45) (m := 115) shared_catalog_044
      (all_slice_append (start := 622) (n := 48) (m := 67) shared_catalog_045
      (all_slice_append (start := 670) (n := 54) (m := 13) shared_catalog_046
      shared_catalog_047)))))))))))))))))))))))))))))))))))))))))))))))
  simpa only [List.drop_zero, List.take_of_length_le far_late_prime_catalog_lengths.2.le] using hChecked

theorem nested_catalog_checks {b : ℕ} (hb : b ∈ partners) :
    nestedCatalogCheck b farNinePrimeList = true := nested_catalog_of_shared hb shared_catalog_checked

#print axioms nested_catalog_checks

end OMA.Erdos1052Z11FarShortElevenPrimeNested
