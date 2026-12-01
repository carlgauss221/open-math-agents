import Erdos1052Z11FarThreeNonseedHighShapeSecondCore000
import Erdos1052Z11FarThreeNonseedHighShapeSecondCore006
import Erdos1052Z11FarThreeNonseedHighShapeSecondCore019
import Erdos1052Z11FarThreeNonseedHighShapeSecondCore055
import Erdos1052Z11FarThreeNonseedHighShapeSecondCore235
import Erdos1052Z11FarThreeNonseedHighShapeSecondCore415
import Erdos1052Z11FarThreeNonseedHighShapeSecondCore595
import Erdos1052Z11FarThreeNonseedHighShapeProfile
import Erdos1052Z11FarThreeNonseedHighShapeSlices

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks

open OMA.Erdos1052Z11FarThreeNonseedHighShapeProfile (highCoreInputs highFreeInputs highCatalogPredecessors)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeTraversal (coreChecksWithFree catalogChecksWithFree)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeSlices (core_checks_join_slices catalog_checks_join_slices)

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000

theorem high_shape_second_core_checked :
    coreChecksWithFree (highFreeInputs 57541523968855453) (highCoreInputs 57541523968855453) = true := by
  have hRows := (core_checks_join_slices (start := 0) (n := 55) (k := 694)
      (core_checks_join_slices (start := 0) (n := 6) (k := 49)
      second_core_000
      (core_checks_join_slices (start := 6) (n := 13) (k := 36)
      second_core_006
      second_core_019))
      (core_checks_join_slices (start := 55) (n := 360) (k := 334)
      (core_checks_join_slices (start := 55) (n := 180) (k := 180)
      second_core_055
      second_core_235)
      (core_checks_join_slices (start := 415) (n := 180) (k := 154)
      second_core_415
      second_core_595)))
  change coreChecksWithFree (highFreeInputs 57541523968855453) (((highCoreInputs 57541523968855453).drop 0).take 749) = true at hRows
  have hCount : (highCoreInputs 57541523968855453).length = 749 := by decide +kernel
  simpa only [List.drop_zero, ← hCount, List.take_length] using hRows

end OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks
