import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_4294967294_slice_2375 :
    (((nearLastSmallParentProducts 4294967294).drop 2375).take 475).all (checkLowParent 4294967294) = true := by
  decide +kernel

theorem parent_4294967294_slice_2850 :
    (((nearLastSmallParentProducts 4294967294).drop 2850).take 475).all (checkLowParent 4294967294) = true := by
  decide +kernel

theorem parent_4294967294_slice_3325 :
    (((nearLastSmallParentProducts 4294967294).drop 3325).take 475).all (checkLowParent 4294967294) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
