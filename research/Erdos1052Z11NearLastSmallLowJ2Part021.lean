import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_503060928764174_slice_0 :
    (((nearLastSmallParentProducts 503060928764174).drop 0).take 475).all (checkLowParent 503060928764174) = true := by
  decide +kernel

theorem parent_503060928764174_slice_475 :
    (((nearLastSmallParentProducts 503060928764174).drop 475).take 475).all (checkLowParent 503060928764174) = true := by
  decide +kernel

theorem parent_503060928764174_slice_950 :
    (((nearLastSmallParentProducts 503060928764174).drop 950).take 89).all (checkLowParent 503060928764174) = true := by
  decide +kernel

theorem parent_503060928764174_exhausted : (nearLastSmallParentProducts 503060928764174).drop 1039 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
