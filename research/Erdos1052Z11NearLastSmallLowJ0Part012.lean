import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_4294955006_slice_0 :
    (((nearLastSmallParentProducts 4294955006).drop 0).take 475).all (checkLowParent 4294955006) = true := by
  decide +kernel

theorem parent_4294955006_slice_475 :
    (((nearLastSmallParentProducts 4294955006).drop 475).take 475).all (checkLowParent 4294955006) = true := by
  decide +kernel

theorem parent_4294955006_slice_950 :
    (((nearLastSmallParentProducts 4294955006).drop 950).take 475).all (checkLowParent 4294955006) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
