import Erdos1052Z11NearLastSmallCompositeRows

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)
open OMA.Erdos1052Z11NearLastSmallCompositeRows (exactLowParent)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_219503472122_slice_0 :
    (((nearLastSmallParentProducts 219503472122).drop 0).take 475).all (checkLowParent 219503472122) = true := by
  decide +kernel

theorem parent_219503472122_slice_475 :
    (((nearLastSmallParentProducts 219503472122).drop 475).take 475).all (exactLowParent 219503472122) = true := by
  decide +kernel

theorem parent_219503472122_slice_950 :
    (((nearLastSmallParentProducts 219503472122).drop 950).take 475).all (checkLowParent 219503472122) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
