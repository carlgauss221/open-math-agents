import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_4294955006_slice_1425 :
    (((nearLastSmallParentProducts 4294955006).drop 1425).take 475).all (checkLowParent 4294955006) = true := by
  decide +kernel

theorem parent_4294955006_slice_1900 :
    (((nearLastSmallParentProducts 4294955006).drop 1900).take 475).all (checkLowParent 4294955006) = true := by
  decide +kernel

theorem parent_4294955006_slice_2375 :
    (((nearLastSmallParentProducts 4294955006).drop 2375).take 475).all (checkLowParent 4294955006) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
