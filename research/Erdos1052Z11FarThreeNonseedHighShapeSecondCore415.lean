import Erdos1052Z11FarThreeNonseedHighShapeProfile
import Erdos1052Z11FarThreeNonseedHighShapeSlices

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks

open OMA.Erdos1052Z11FarThreeNonseedHighShapeProfile (highCoreInputs highFreeInputs highCatalogPredecessors)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeTraversal (coreChecksWithFree catalogChecksWithFree)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeSlices (core_checks_join_slices catalog_checks_join_slices)

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000

theorem second_core_415 :
    coreChecksWithFree (highFreeInputs 57541523968855453) (((highCoreInputs 57541523968855453).drop 415).take 180) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks
