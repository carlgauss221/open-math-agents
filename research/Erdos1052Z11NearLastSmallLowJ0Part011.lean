import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_1814078282_slice_3325 :
    (((nearLastSmallParentProducts 1814078282).drop 3325).take 475).all (checkLowParent 1814078282) = true := by
  decide +kernel

theorem parent_1814078282_slice_3800 :
    (((nearLastSmallParentProducts 1814078282).drop 3800).take 475).all (checkLowParent 1814078282) = true := by
  decide +kernel

theorem parent_1814078282_slice_4275 :
    (((nearLastSmallParentProducts 1814078282).drop 4275).take 287).all (checkLowParent 1814078282) = true := by
  decide +kernel

theorem parent_1814078282_exhausted : (nearLastSmallParentProducts 1814078282).drop 4562 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
