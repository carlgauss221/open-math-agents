import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_3930163511294_slice_1900 :
    (((nearLastSmallParentProducts 3930163511294).drop 1900).take 10).all (checkLowParent 3930163511294) = true := by
  decide +kernel

theorem parent_3930163511294_exhausted : (nearLastSmallParentProducts 3930163511294).drop 1910 = [] := by
  decide +kernel

theorem parent_4157528336894_slice_0 :
    (((nearLastSmallParentProducts 4157528336894).drop 0).take 475).all (checkLowParent 4157528336894) = true := by
  decide +kernel

theorem parent_4157528336894_slice_475 :
    (((nearLastSmallParentProducts 4157528336894).drop 475).take 475).all (checkLowParent 4157528336894) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
