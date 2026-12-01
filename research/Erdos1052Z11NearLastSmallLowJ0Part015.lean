import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_4294955006_exhausted : (nearLastSmallParentProducts 4294955006).drop 4186 = [] := by
  decide +kernel

theorem parent_4294967294_slice_0 :
    (((nearLastSmallParentProducts 4294967294).drop 0).take 475).all (checkLowParent 4294967294) = true := by
  decide +kernel

theorem parent_4294967294_slice_475 :
    (((nearLastSmallParentProducts 4294967294).drop 475).take 475).all (checkLowParent 4294967294) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
