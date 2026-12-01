import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_4294967294_slice_3800 :
    (((nearLastSmallParentProducts 4294967294).drop 3800).take 386).all (checkLowParent 4294967294) = true := by
  decide +kernel

theorem parent_4294967294_exhausted : (nearLastSmallParentProducts 4294967294).drop 4186 = [] := by
  decide +kernel

theorem parent_5236088174_slice_0 :
    (((nearLastSmallParentProducts 5236088174).drop 0).take 475).all (checkLowParent 5236088174) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
