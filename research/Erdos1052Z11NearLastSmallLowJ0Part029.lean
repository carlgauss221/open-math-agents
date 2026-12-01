import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_54875873534_slice_2375 :
    (((nearLastSmallParentProducts 54875873534).drop 2375).take 475).all (checkLowParent 54875873534) = true := by
  decide +kernel

theorem parent_54875873534_slice_2850 :
    (((nearLastSmallParentProducts 54875873534).drop 2850).take 327).all (checkLowParent 54875873534) = true := by
  decide +kernel

theorem parent_54875873534_exhausted : (nearLastSmallParentProducts 54875873534).drop 3177 = [] := by
  decide +kernel

theorem parent_330061174526_slice_0 :
    (((nearLastSmallParentProducts 330061174526).drop 0).take 475).all (checkLowParent 330061174526) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
