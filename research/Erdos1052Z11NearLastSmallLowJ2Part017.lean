import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_3930163511054_slice_1425 :
    (((nearLastSmallParentProducts 3930163511054).drop 1425).take 475).all (checkLowParent 3930163511054) = true := by
  decide +kernel

theorem parent_3930163511054_slice_1900 :
    (((nearLastSmallParentProducts 3930163511054).drop 1900).take 10).all (checkLowParent 3930163511054) = true := by
  decide +kernel

theorem parent_3930163511054_exhausted : (nearLastSmallParentProducts 3930163511054).drop 1910 = [] := by
  decide +kernel

theorem parent_6639980697614_slice_0 :
    (((nearLastSmallParentProducts 6639980697614).drop 0).take 475).all (checkLowParent 6639980697614) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
