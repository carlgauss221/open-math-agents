import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_29282_slice_4275 :
    (((nearLastSmallParentProducts 29282).drop 4275).take 475).all (checkLowParent 29282) = true := by
  decide +kernel

theorem parent_29282_slice_4750 :
    (((nearLastSmallParentProducts 29282).drop 4750).take 475).all (checkLowParent 29282) = true := by
  decide +kernel

theorem parent_29282_slice_5225 :
    (((nearLastSmallParentProducts 29282).drop 5225).take 475).all (checkLowParent 29282) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
