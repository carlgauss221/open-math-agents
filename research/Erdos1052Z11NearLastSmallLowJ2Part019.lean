import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_39937402117646_slice_0 :
    (((nearLastSmallParentProducts 39937402117646).drop 0).take 475).all (checkLowParent 39937402117646) = true := by
  decide +kernel

theorem parent_39937402117646_slice_475 :
    (((nearLastSmallParentProducts 39937402117646).drop 475).take 475).all (checkLowParent 39937402117646) = true := by
  decide +kernel

theorem parent_39937402117646_slice_950 :
    (((nearLastSmallParentProducts 39937402117646).drop 950).take 475).all (checkLowParent 39937402117646) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
