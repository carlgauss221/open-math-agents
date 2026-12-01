import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_32480690174_slice_3325 :
    (((nearLastSmallParentProducts 32480690174).drop 3325).take 39).all (checkLowParent 32480690174) = true := by
  decide +kernel

theorem parent_32480690174_exhausted : (nearLastSmallParentProducts 32480690174).drop 3364 = [] := by
  decide +kernel

theorem parent_54875873534_slice_0 :
    (((nearLastSmallParentProducts 54875873534).drop 0).take 475).all (checkLowParent 54875873534) = true := by
  decide +kernel

theorem parent_54875873534_slice_475 :
    (((nearLastSmallParentProducts 54875873534).drop 475).take 475).all (checkLowParent 54875873534) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
