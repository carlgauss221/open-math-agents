import Erdos1052Z11FarMiddleElevenSharedCatalogRows000
import Erdos1052Z11FarMiddleElevenSharedCatalogRows001
import Erdos1052Z11FarMiddleElevenSharedCatalogRows002
import Erdos1052Z11FarMiddleElevenSharedCatalogGroup003To005
import Erdos1052Z11FarMiddleElevenSharedCatalogGroup006To009
import Erdos1052Z11FarMiddleElevenSharedCatalogGroup010To013
import Erdos1052Z11FarMiddleElevenSharedCatalogGroup014To017
import Erdos1052Z11FarMiddleElevenSharedCatalogGroup018To021
import Erdos1052Z11FarMiddleElevenSharedCatalogGroup022To026
import Erdos1052Z11FarMiddleElevenSharedCatalogGroup027To031
import Erdos1052Z11FarMiddleElevenSharedCatalogGroup032To035
import Erdos1052Z11FarMiddleElevenSharedCatalogGroup036To038
import Erdos1052Z11FarShortElevenSlices

namespace OMA.Erdos1052Z11FarMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_slice_append)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_late_prime_catalog_lengths)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private theorem shared_catalog_checked :
    sharedCatalogCheck farNinePrimeList = true := by
  have hChecked : sharedCatalogCheck ((farNinePrimeList.drop 0).take 737) = true := by
    unfold sharedCatalogCheck
    exact (all_slice_append (start := 0) (n := 3) (m := 734) middle_shared_catalog_000
      (all_slice_append (start := 3) (n := 4) (m := 730) middle_shared_catalog_001
      (all_slice_append (start := 7) (n := 4) (m := 726) middle_shared_catalog_002
      (all_slice_append (start := 11) (n := 4) (m := 722) middle_shared_catalog_003
      (all_slice_append (start := 15) (n := 5) (m := 717) middle_shared_catalog_004
      (all_slice_append (start := 20) (n := 5) (m := 712) middle_shared_catalog_005
      (all_slice_append (start := 25) (n := 5) (m := 707) middle_shared_catalog_006
      (all_slice_append (start := 30) (n := 6) (m := 701) middle_shared_catalog_007
      (all_slice_append (start := 36) (n := 6) (m := 695) middle_shared_catalog_008
      (all_slice_append (start := 42) (n := 7) (m := 688) middle_shared_catalog_009
      (all_slice_append (start := 49) (n := 8) (m := 680) middle_shared_catalog_010
      (all_slice_append (start := 57) (n := 9) (m := 671) middle_shared_catalog_011
      (all_slice_append (start := 66) (n := 9) (m := 662) middle_shared_catalog_012
      (all_slice_append (start := 75) (n := 10) (m := 652) middle_shared_catalog_013
      (all_slice_append (start := 85) (n := 11) (m := 641) middle_shared_catalog_014
      (all_slice_append (start := 96) (n := 12) (m := 629) middle_shared_catalog_015
      (all_slice_append (start := 108) (n := 13) (m := 616) middle_shared_catalog_016
      (all_slice_append (start := 121) (n := 13) (m := 603) middle_shared_catalog_017
      (all_slice_append (start := 134) (n := 14) (m := 589) middle_shared_catalog_018
      (all_slice_append (start := 148) (n := 15) (m := 574) middle_shared_catalog_019
      (all_slice_append (start := 163) (n := 16) (m := 558) middle_shared_catalog_020
      (all_slice_append (start := 179) (n := 17) (m := 541) middle_shared_catalog_021
      (all_slice_append (start := 196) (n := 18) (m := 523) middle_shared_catalog_022
      (all_slice_append (start := 214) (n := 19) (m := 504) middle_shared_catalog_023
      (all_slice_append (start := 233) (n := 21) (m := 483) middle_shared_catalog_024
      (all_slice_append (start := 254) (n := 22) (m := 461) middle_shared_catalog_025
      (all_slice_append (start := 276) (n := 23) (m := 438) middle_shared_catalog_026
      (all_slice_append (start := 299) (n := 25) (m := 413) middle_shared_catalog_027
      (all_slice_append (start := 324) (n := 27) (m := 386) middle_shared_catalog_028
      (all_slice_append (start := 351) (n := 29) (m := 357) middle_shared_catalog_029
      (all_slice_append (start := 380) (n := 31) (m := 326) middle_shared_catalog_030
      (all_slice_append (start := 411) (n := 33) (m := 293) middle_shared_catalog_031
      (all_slice_append (start := 444) (n := 35) (m := 258) middle_shared_catalog_032
      (all_slice_append (start := 479) (n := 38) (m := 220) middle_shared_catalog_033
      (all_slice_append (start := 517) (n := 41) (m := 179) middle_shared_catalog_034
      (all_slice_append (start := 558) (n := 45) (m := 134) middle_shared_catalog_035
      (all_slice_append (start := 603) (n := 49) (m := 85) middle_shared_catalog_036
      (all_slice_append (start := 652) (n := 54) (m := 31) middle_shared_catalog_037
      middle_shared_catalog_038))))))))))))))))))))))))))))))))))))))
  simpa only [List.drop_zero, List.take_of_length_le far_late_prime_catalog_lengths.2.le] using hChecked

/-- Every admissible earlier exterior in the catalog passes the five seed checks. -/
theorem nested_catalog_checks {b : ℕ} (hb : b ∈ partners) :
    nestedCatalogCheck b farNinePrimeList = true := nested_catalog_of_shared hb shared_catalog_checked

#print axioms nested_catalog_checks

end OMA.Erdos1052Z11FarMiddleElevenNestedKernel
