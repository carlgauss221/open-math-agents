import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_57541523968855454_slice_475 :
    (((nearLastSmallParentProducts 57541523968855454).drop 475).take 85).all (checkLowParent 57541523968855454) = true := by
  decide +kernel

theorem parent_57541523968855454_exhausted : (nearLastSmallParentProducts 57541523968855454).drop 560 = [] := by
  decide +kernel

theorem parent_60870372380465054_slice_0 :
    (((nearLastSmallParentProducts 60870372380465054).drop 0).take 475).all (checkLowParent 60870372380465054) = true := by
  decide +kernel

theorem parent_60870372380465054_slice_475 :
    (((nearLastSmallParentProducts 60870372380465054).drop 475).take 82).all (checkLowParent 60870372380465054) = true := by
  decide +kernel

theorem parent_60870372380465054_exhausted : (nearLastSmallParentProducts 60870372380465054).drop 557 = [] := by
  decide +kernel

def group011 : List ℕ := [
  6951735282857327006
]

theorem group011_checked : group011.all checkLowMultiplier = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
