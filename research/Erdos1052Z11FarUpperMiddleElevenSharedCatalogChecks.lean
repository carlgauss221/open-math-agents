import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup000To003
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup004To007
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup008To011
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup012To015
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup016To019
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup020To023
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup024To027
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup028To031
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup032To035
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup036To039
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup040To043
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup044To047
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup048To051
import Erdos1052Z11FarUpperMiddleElevenSharedCatalogGroup052To053
import Erdos1052Z11FarShortElevenSlices

namespace OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel

open OMA.Erdos1052Z11FarShortElevenSeedShapes (all_slice_append)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList far_late_prime_catalog_lengths)
open OMA.Erdos1052Z11DivisorsAfterSmallestPairsCore41 (partners)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000

private theorem shared_catalog_checked :
    sharedCatalogCheck farNinePrimeList = true := by
  have hChecked : sharedCatalogCheck ((farNinePrimeList.drop 0).take 737) = true := by
    unfold sharedCatalogCheck
    exact (all_slice_append (start := 0) (n := 2) (m := 735) upper_middle_shared_catalog_000
      (all_slice_append (start := 2) (n := 2) (m := 733) upper_middle_shared_catalog_001
      (all_slice_append (start := 4) (n := 3) (m := 730) upper_middle_shared_catalog_002
      (all_slice_append (start := 7) (n := 2) (m := 728) upper_middle_shared_catalog_003
      (all_slice_append (start := 9) (n := 2) (m := 726) upper_middle_shared_catalog_004
      (all_slice_append (start := 11) (n := 3) (m := 723) upper_middle_shared_catalog_005
      (all_slice_append (start := 14) (n := 2) (m := 721) upper_middle_shared_catalog_006
      (all_slice_append (start := 16) (n := 3) (m := 718) upper_middle_shared_catalog_007
      (all_slice_append (start := 19) (n := 3) (m := 715) upper_middle_shared_catalog_008
      (all_slice_append (start := 22) (n := 3) (m := 712) upper_middle_shared_catalog_009
      (all_slice_append (start := 25) (n := 3) (m := 709) upper_middle_shared_catalog_010
      (all_slice_append (start := 28) (n := 3) (m := 706) upper_middle_shared_catalog_011
      (all_slice_append (start := 31) (n := 3) (m := 703) upper_middle_shared_catalog_012
      (all_slice_append (start := 34) (n := 4) (m := 699) upper_middle_shared_catalog_013
      (all_slice_append (start := 38) (n := 4) (m := 695) upper_middle_shared_catalog_014
      (all_slice_append (start := 42) (n := 4) (m := 691) upper_middle_shared_catalog_015
      (all_slice_append (start := 46) (n := 5) (m := 686) upper_middle_shared_catalog_016
      (all_slice_append (start := 51) (n := 4) (m := 682) upper_middle_shared_catalog_017
      (all_slice_append (start := 55) (n := 6) (m := 676) upper_middle_shared_catalog_018
      (all_slice_append (start := 61) (n := 6) (m := 670) upper_middle_shared_catalog_019
      (all_slice_append (start := 67) (n := 7) (m := 663) upper_middle_shared_catalog_020
      (all_slice_append (start := 74) (n := 6) (m := 657) upper_middle_shared_catalog_021
      (all_slice_append (start := 80) (n := 7) (m := 650) upper_middle_shared_catalog_022
      (all_slice_append (start := 87) (n := 8) (m := 642) upper_middle_shared_catalog_023
      (all_slice_append (start := 95) (n := 9) (m := 633) upper_middle_shared_catalog_024
      (all_slice_append (start := 104) (n := 8) (m := 625) upper_middle_shared_catalog_025
      (all_slice_append (start := 112) (n := 10) (m := 615) upper_middle_shared_catalog_026
      (all_slice_append (start := 122) (n := 11) (m := 604) upper_middle_shared_catalog_027
      (all_slice_append (start := 133) (n := 11) (m := 593) upper_middle_shared_catalog_028
      (all_slice_append (start := 144) (n := 12) (m := 581) upper_middle_shared_catalog_029
      (all_slice_append (start := 156) (n := 12) (m := 569) upper_middle_shared_catalog_030
      (all_slice_append (start := 168) (n := 13) (m := 556) upper_middle_shared_catalog_031
      (all_slice_append (start := 181) (n := 14) (m := 542) upper_middle_shared_catalog_032
      (all_slice_append (start := 195) (n := 14) (m := 528) upper_middle_shared_catalog_033
      (all_slice_append (start := 209) (n := 15) (m := 513) upper_middle_shared_catalog_034
      (all_slice_append (start := 224) (n := 16) (m := 497) upper_middle_shared_catalog_035
      (all_slice_append (start := 240) (n := 17) (m := 480) upper_middle_shared_catalog_036
      (all_slice_append (start := 257) (n := 17) (m := 463) upper_middle_shared_catalog_037
      (all_slice_append (start := 274) (n := 18) (m := 445) upper_middle_shared_catalog_038
      (all_slice_append (start := 292) (n := 19) (m := 426) upper_middle_shared_catalog_039
      (all_slice_append (start := 311) (n := 21) (m := 405) upper_middle_shared_catalog_040
      (all_slice_append (start := 332) (n := 22) (m := 383) upper_middle_shared_catalog_041
      (all_slice_append (start := 354) (n := 23) (m := 360) upper_middle_shared_catalog_042
      (all_slice_append (start := 377) (n := 25) (m := 335) upper_middle_shared_catalog_043
      (all_slice_append (start := 402) (n := 26) (m := 309) upper_middle_shared_catalog_044
      (all_slice_append (start := 428) (n := 27) (m := 282) upper_middle_shared_catalog_045
      (all_slice_append (start := 455) (n := 29) (m := 253) upper_middle_shared_catalog_046
      (all_slice_append (start := 484) (n := 30) (m := 223) upper_middle_shared_catalog_047
      (all_slice_append (start := 514) (n := 32) (m := 191) upper_middle_shared_catalog_048
      (all_slice_append (start := 546) (n := 35) (m := 156) upper_middle_shared_catalog_049
      (all_slice_append (start := 581) (n := 38) (m := 118) upper_middle_shared_catalog_050
      (all_slice_append (start := 619) (n := 40) (m := 78) upper_middle_shared_catalog_051
      (all_slice_append (start := 659) (n := 43) (m := 35) upper_middle_shared_catalog_052
      upper_middle_shared_catalog_053)))))))))))))))))))))))))))))))))))))))))))))))))))))
  simpa only [List.drop_zero, List.take_of_length_le far_late_prime_catalog_lengths.2.le] using hChecked

/-- Every admissible earlier exterior in the catalog passes the nineteen seed checks. -/
theorem nested_catalog_checks {b : ℕ} (hb : b ∈ partners) :
    nestedCatalogCheck b farNinePrimeList = true := nested_catalog_of_shared hb shared_catalog_checked

#print axioms nested_catalog_checks

end OMA.Erdos1052Z11FarUpperMiddleElevenNestedKernel
