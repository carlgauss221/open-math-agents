import Erdos1052Z11FarThreeNonseedHighShapeSecondCatalog000
import Erdos1052Z11FarThreeNonseedHighShapeSecondCatalog024
import Erdos1052Z11FarThreeNonseedHighShapeSecondCatalog059
import Erdos1052Z11FarThreeNonseedHighShapeSecondCatalog119
import Erdos1052Z11FarThreeNonseedHighShapeSecondCatalog226
import Erdos1052Z11FarThreeNonseedHighShapeSecondCatalog406
import Erdos1052Z11FarThreeNonseedHighShapeSecondCatalog586
import Erdos1052Z11FarThreeNonseedHighShapeProfile
import Erdos1052Z11FarThreeNonseedHighShapeSlices

namespace OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks

open OMA.Erdos1052Z11FarThreeNonseedHighShapeProfile (highCoreInputs highFreeInputs highCatalogPredecessors)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeTraversal (coreChecksWithFree catalogChecksWithFree)
open OMA.Erdos1052Z11FarThreeNonseedHighShapeSlices (core_checks_join_slices catalog_checks_join_slices)

set_option maxRecDepth 22000
set_option maxHeartbeats 24000000

theorem high_shape_second_catalog_checked :
    catalogChecksWithFree (highFreeInputs 57541523968855453) highCatalogPredecessors = true := by
  have hRows := (catalog_checks_join_slices (start := 0) (n := 119) (k := 618)
      (catalog_checks_join_slices (start := 0) (n := 24) (k := 95)
      second_catalog_000
      (catalog_checks_join_slices (start := 24) (n := 35) (k := 60)
      second_catalog_024
      second_catalog_059))
      (catalog_checks_join_slices (start := 119) (n := 287) (k := 331)
      (catalog_checks_join_slices (start := 119) (n := 107) (k := 180)
      second_catalog_119
      second_catalog_226)
      (catalog_checks_join_slices (start := 406) (n := 180) (k := 151)
      second_catalog_406
      second_catalog_586)))
  change catalogChecksWithFree (highFreeInputs 57541523968855453) ((highCatalogPredecessors.drop 0).take 737) = true at hRows
  have hCount : highCatalogPredecessors.length = 737 := by decide +kernel
  simpa only [List.drop_zero, ← hCount, List.take_length] using hRows

end OMA.Erdos1052Z11FarThreeNonseedHighShapeChecks
