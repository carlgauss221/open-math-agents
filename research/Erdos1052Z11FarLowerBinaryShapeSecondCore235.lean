import Erdos1052Z11FarThreeNonseedHighShapeProfile
import Erdos1052Z11FarLowerBinaryShapeSlices

namespace OMA.Erdos1052Z11FarLowerBinaryShapeChecks

open OMA.Erdos1052Z11FarThreeNonseedHighShapeProfile (highCoreInputs highFreeInputs highCatalogPredecessors)
open OMA.Erdos1052Z11FarLowerBinaryShapeTraversal (coreChecksWithFree catalogChecksWithFree)
open OMA.Erdos1052Z11FarLowerBinaryShapeSlices (core_checks_join_slices catalog_checks_join_slices)

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000

theorem second_core_235 :
    coreChecksWithFree (highFreeInputs 57541523968855453) (((highCoreInputs 57541523968855453).drop 235).take 180) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarLowerBinaryShapeChecks
