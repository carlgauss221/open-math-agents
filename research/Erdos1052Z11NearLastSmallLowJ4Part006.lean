import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_26559920126762_slice_950 :
    (((nearLastSmallParentProducts 26559920126762).drop 950).take 475).all (checkLowParent 26559920126762) = true := by
  decide +kernel

theorem parent_26559920126762_slice_1425 :
    (((nearLastSmallParentProducts 26559920126762).drop 1425).take 93).all (checkLowParent 26559920126762) = true := by
  decide +kernel

theorem parent_26559920126762_exhausted : (nearLastSmallParentProducts 26559920126762).drop 1518 = [] := by
  decide +kernel

theorem parent_62882436242846_slice_0 :
    (((nearLastSmallParentProducts 62882436242846).drop 0).take 475).all (checkLowParent 62882436242846) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
