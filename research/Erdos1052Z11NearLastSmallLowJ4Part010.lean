import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_76661566955534_exhausted : (nearLastSmallParentProducts 76661566955534).drop 1323 = [] := by
  decide +kernel

theorem parent_100429706737382_slice_0 :
    (((nearLastSmallParentProducts 100429706737382).drop 0).take 475).all (checkLowParent 100429706737382) = true := by
  decide +kernel

theorem parent_100429706737382_slice_475 :
    (((nearLastSmallParentProducts 100429706737382).drop 475).take 475).all (checkLowParent 100429706737382) = true := by
  decide +kernel

theorem parent_100429706737382_slice_950 :
    (((nearLastSmallParentProducts 100429706737382).drop 950).take 345).all (checkLowParent 100429706737382) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
