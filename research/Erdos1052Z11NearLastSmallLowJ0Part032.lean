import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_3930163511294_slice_475 :
    (((nearLastSmallParentProducts 3930163511294).drop 475).take 475).all (checkLowParent 3930163511294) = true := by
  decide +kernel

theorem parent_3930163511294_slice_950 :
    (((nearLastSmallParentProducts 3930163511294).drop 950).take 475).all (checkLowParent 3930163511294) = true := by
  decide +kernel

theorem parent_3930163511294_slice_1425 :
    (((nearLastSmallParentProducts 3930163511294).drop 1425).take 475).all (checkLowParent 3930163511294) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
