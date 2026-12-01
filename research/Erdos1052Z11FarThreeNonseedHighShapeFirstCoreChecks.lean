import Erdos1052Z11FarThreeNonseedHighShapeFirstCore000
import Erdos1052Z11FarThreeNonseedHighShapeFirstCore006
import Erdos1052Z11FarThreeNonseedHighShapeFirstCore019
import Erdos1052Z11FarThreeNonseedHighShapeFirstCore057
import Erdos1052Z11FarThreeNonseedHighShapeFirstCore237
import Erdos1052Z11FarThreeNonseedHighShapeFirstCore417
import Erdos1052Z11FarThreeNonseedHighShapeFirstCore597
import Erdos1052Z11FarThreeNonseedHighShapeProfile
import Erdos1052Z11FarThreeNonseedHighShapeSlices

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks

open OMA.Erdos1052Z11FarThreeNonseedHighShapeProfile (highCoreInputs highFreeInputs highCatalogPredecessors)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeTraversal (coreChecksWithFree catalogChecksWithFree)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeSlices (core_checks_join_slices catalog_checks_join_slices)

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000

theorem high_shape_first_core_checked :
    coreChecksWithFree (highFreeInputs 57541523965341613) (highCoreInputs 57541523965341613) = true := by
  have hRows := (core_checks_join_slices (start := 0) (n := 57) (k := 655)
      (core_checks_join_slices (start := 0) (n := 6) (k := 51)
      first_core_000
      (core_checks_join_slices (start := 6) (n := 13) (k := 38)
      first_core_006
      first_core_019))
      (core_checks_join_slices (start := 57) (n := 360) (k := 295)
      (core_checks_join_slices (start := 57) (n := 180) (k := 180)
      first_core_057
      first_core_237)
      (core_checks_join_slices (start := 417) (n := 180) (k := 115)
      first_core_417
      first_core_597)))
  change coreChecksWithFree (highFreeInputs 57541523965341613) (((highCoreInputs 57541523965341613).drop 0).take 712) = true at hRows
  have hCount : (highCoreInputs 57541523965341613).length = 712 := by decide +kernel
  simpa only [List.drop_zero, ← hCount, List.take_length] using hRows

end OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks
