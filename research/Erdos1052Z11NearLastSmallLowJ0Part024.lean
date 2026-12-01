import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_6859484102_slice_3325 :
    (((nearLastSmallParentProducts 6859484102).drop 3325).take 475).all (checkLowParent 6859484102) = true := by
  decide +kernel

theorem parent_6859484102_slice_3800 :
    (((nearLastSmallParentProducts 6859484102).drop 3800).take 186).all (checkLowParent 6859484102) = true := by
  decide +kernel

theorem parent_6859484102_exhausted : (nearLastSmallParentProducts 6859484102).drop 3986 = [] := by
  decide +kernel

theorem parent_32480690174_slice_0 :
    (((nearLastSmallParentProducts 32480690174).drop 0).take 475).all (checkLowParent 32480690174) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
