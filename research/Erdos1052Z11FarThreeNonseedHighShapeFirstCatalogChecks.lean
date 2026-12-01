import Erdos1052Z11FarThreeNonseedHighShapeFirstCatalog000
import Erdos1052Z11FarThreeNonseedHighShapeFirstCatalog025
import Erdos1052Z11FarThreeNonseedHighShapeFirstCatalog063
import Erdos1052Z11FarThreeNonseedHighShapeFirstCatalog124
import Erdos1052Z11FarThreeNonseedHighShapeFirstCatalog236
import Erdos1052Z11FarThreeNonseedHighShapeFirstCatalog416
import Erdos1052Z11FarThreeNonseedHighShapeFirstCatalog596
import Erdos1052Z11FarThreeNonseedHighShapeProfile
import Erdos1052Z11FarThreeNonseedHighShapeSlices

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks

open OMA.Erdos1052Z11FarThreeNonseedHighShapeProfile (highCoreInputs highFreeInputs highCatalogPredecessors)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeTraversal (coreChecksWithFree catalogChecksWithFree)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeSlices (core_checks_join_slices catalog_checks_join_slices)

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000

theorem high_shape_first_catalog_checked :
    catalogChecksWithFree (highFreeInputs 57541523965341613) highCatalogPredecessors = true := by
  have hRows := (catalog_checks_join_slices (start := 0) (n := 124) (k := 613)
      (catalog_checks_join_slices (start := 0) (n := 25) (k := 99)
      first_catalog_000
      (catalog_checks_join_slices (start := 25) (n := 38) (k := 61)
      first_catalog_025
      first_catalog_063))
      (catalog_checks_join_slices (start := 124) (n := 292) (k := 321)
      (catalog_checks_join_slices (start := 124) (n := 112) (k := 180)
      first_catalog_124
      first_catalog_236)
      (catalog_checks_join_slices (start := 416) (n := 180) (k := 141)
      first_catalog_416
      first_catalog_596)))
  change catalogChecksWithFree (highFreeInputs 57541523965341613) ((highCatalogPredecessors.drop 0).take 737) = true at hRows
  have hCount : highCatalogPredecessors.length = 737 := by decide +kernel
  simpa only [List.drop_zero, ← hCount, List.take_length] using hRows

end OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks
