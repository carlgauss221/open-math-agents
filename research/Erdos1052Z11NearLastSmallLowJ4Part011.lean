import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_100429706737382_exhausted : (nearLastSmallParentProducts 100429706737382).drop 1295 = [] := by
  decide +kernel

theorem parent_475549784837534_slice_0 :
    (((nearLastSmallParentProducts 475549784837534).drop 0).take 475).all (checkLowParent 475549784837534) = true := by
  decide +kernel

theorem parent_475549784837534_slice_475 :
    (((nearLastSmallParentProducts 475549784837534).drop 475).take 475).all (checkLowParent 475549784837534) = true := by
  decide +kernel

theorem parent_475549784837534_slice_950 :
    (((nearLastSmallParentProducts 475549784837534).drop 950).take 95).all (checkLowParent 475549784837534) = true := by
  decide +kernel

theorem parent_475549784837534_exhausted : (nearLastSmallParentProducts 475549784837534).drop 1045 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
