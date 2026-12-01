import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_29282_slice_1425 :
    (((nearLastSmallParentProducts 29282).drop 1425).take 475).all (checkLowParent 29282) = true := by
  decide +kernel

theorem parent_29282_slice_1900 :
    (((nearLastSmallParentProducts 29282).drop 1900).take 475).all (checkLowParent 29282) = true := by
  decide +kernel

theorem parent_29282_slice_2375 :
    (((nearLastSmallParentProducts 29282).drop 2375).take 475).all (checkLowParent 29282) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
