import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_29282_slice_0 :
    (((nearLastSmallParentProducts 29282).drop 0).take 475).all (checkLowParent 29282) = true := by
  decide +kernel

theorem parent_29282_slice_475 :
    (((nearLastSmallParentProducts 29282).drop 475).take 475).all (checkLowParent 29282) = true := by
  decide +kernel

theorem parent_29282_slice_950 :
    (((nearLastSmallParentProducts 29282).drop 950).take 475).all (checkLowParent 29282) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
