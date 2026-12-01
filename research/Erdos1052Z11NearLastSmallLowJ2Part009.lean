import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_519689555726_slice_1425 :
    (((nearLastSmallParentProducts 519689555726).drop 1425).take 475).all (checkLowParent 519689555726) = true := by
  decide +kernel

theorem parent_519689555726_slice_1900 :
    (((nearLastSmallParentProducts 519689555726).drop 1900).take 475).all (checkLowParent 519689555726) = true := by
  decide +kernel

theorem parent_519689555726_slice_2375 :
    (((nearLastSmallParentProducts 519689555726).drop 2375).take 83).all (checkLowParent 519689555726) = true := by
  decide +kernel

theorem parent_519689555726_exhausted : (nearLastSmallParentProducts 519689555726).drop 2458 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
