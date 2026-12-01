import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_1199426299663766_slice_0 :
    (((nearLastSmallParentProducts 1199426299663766).drop 0).take 475).all (checkLowParent 1199426299663766) = true := by
  decide +kernel

theorem parent_1199426299663766_slice_475 :
    (((nearLastSmallParentProducts 1199426299663766).drop 475).take 471).all (checkLowParent 1199426299663766) = true := by
  decide +kernel

theorem parent_1199426299663766_exhausted : (nearLastSmallParentProducts 1199426299663766).drop 946 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
