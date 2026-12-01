import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_4294955006_slice_2850 :
    (((nearLastSmallParentProducts 4294955006).drop 2850).take 475).all (checkLowParent 4294955006) = true := by
  decide +kernel

theorem parent_4294955006_slice_3325 :
    (((nearLastSmallParentProducts 4294955006).drop 3325).take 475).all (checkLowParent 4294955006) = true := by
  decide +kernel

theorem parent_4294955006_slice_3800 :
    (((nearLastSmallParentProducts 4294955006).drop 3800).take 386).all (checkLowParent 4294955006) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
