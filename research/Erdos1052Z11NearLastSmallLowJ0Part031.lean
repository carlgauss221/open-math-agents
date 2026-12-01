import Erdos1052Z11NearLastSmallCompositeRows
import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

open OMA.Erdos1052Z11NearLastSmallCompositeRows (exactLowParent)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_330061174526_slice_1900 :
    (((nearLastSmallParentProducts 330061174526).drop 1900).take 475).all (checkLowParent 330061174526) = true := by
  decide +kernel

theorem parent_330061174526_slice_2375 :
    (((nearLastSmallParentProducts 330061174526).drop 2375).take 224).all (exactLowParent 330061174526) = true := by
  decide +kernel

theorem parent_330061174526_exhausted : (nearLastSmallParentProducts 330061174526).drop 2599 = [] := by
  decide +kernel

theorem parent_3930163511294_slice_0 :
    (((nearLastSmallParentProducts 3930163511294).drop 0).take 475).all (checkLowParent 3930163511294) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
