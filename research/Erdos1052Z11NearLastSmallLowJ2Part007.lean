import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_219503472122_slice_1425 :
    (((nearLastSmallParentProducts 219503472122).drop 1425).take 475).all (checkLowParent 219503472122) = true := by
  decide +kernel

theorem parent_219503472122_slice_1900 :
    (((nearLastSmallParentProducts 219503472122).drop 1900).take 475).all (checkLowParent 219503472122) = true := by
  decide +kernel

theorem parent_219503472122_slice_2375 :
    (((nearLastSmallParentProducts 219503472122).drop 2375).take 364).all (checkLowParent 219503472122) = true := by
  decide +kernel

theorem parent_219503472122_exhausted : (nearLastSmallParentProducts 219503472122).drop 2739 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
