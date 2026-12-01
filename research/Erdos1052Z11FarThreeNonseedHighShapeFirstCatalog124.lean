import Erdos1052Z11FarThreeNonseedHighShapeProfile
import Erdos1052Z11FarThreeNonseedHighShapeSlices

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks

open OMA.Erdos1052Z11FarThreeNonseedHighShapeProfile (highCoreInputs highFreeInputs highCatalogPredecessors)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeTraversal (coreChecksWithFree catalogChecksWithFree)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeSlices (core_checks_join_slices catalog_checks_join_slices)

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000

theorem first_catalog_124 :
    catalogChecksWithFree (highFreeInputs 57541523965341613) ((highCatalogPredecessors.drop 124).take 112) = true := by
  decide +kernel

end OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks
