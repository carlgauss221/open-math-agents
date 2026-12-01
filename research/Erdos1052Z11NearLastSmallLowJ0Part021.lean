import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_5236088174_slice_3325 :
    (((nearLastSmallParentProducts 5236088174).drop 3325).take 475).all (checkLowParent 5236088174) = true := by
  decide +kernel

theorem parent_5236088174_slice_3800 :
    (((nearLastSmallParentProducts 5236088174).drop 3800).take 298).all (checkLowParent 5236088174) = true := by
  decide +kernel

theorem parent_5236088174_exhausted : (nearLastSmallParentProducts 5236088174).drop 4098 = [] := by
  decide +kernel

theorem parent_6859484102_slice_0 :
    (((nearLastSmallParentProducts 6859484102).drop 0).take 475).all (checkLowParent 6859484102) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
