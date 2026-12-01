import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_803437664411294_slice_0 :
    (((nearLastSmallParentProducts 803437664411294).drop 0).take 475).all (checkLowParent 803437664411294) = true := by
  decide +kernel

theorem parent_803437664411294_slice_475 :
    (((nearLastSmallParentProducts 803437664411294).drop 475).take 475).all (checkLowParent 803437664411294) = true := by
  decide +kernel

theorem parent_803437664411294_slice_950 :
    (((nearLastSmallParentProducts 803437664411294).drop 950).take 37).all (checkLowParent 803437664411294) = true := by
  decide +kernel

theorem parent_803437664411294_exhausted : (nearLastSmallParentProducts 803437664411294).drop 987 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
