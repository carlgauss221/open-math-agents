import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_5236088174_slice_1900 :
    (((nearLastSmallParentProducts 5236088174).drop 1900).take 475).all (checkLowParent 5236088174) = true := by
  decide +kernel

theorem parent_5236088174_slice_2375 :
    (((nearLastSmallParentProducts 5236088174).drop 2375).take 475).all (checkLowParent 5236088174) = true := by
  decide +kernel

theorem parent_5236088174_slice_2850 :
    (((nearLastSmallParentProducts 5236088174).drop 2850).take 475).all (checkLowParent 5236088174) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
