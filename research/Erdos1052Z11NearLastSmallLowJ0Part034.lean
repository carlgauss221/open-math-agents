import Erdos1052Z11NearLastSmallCompositeRows
import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

open OMA.Erdos1052Z11NearLastSmallCompositeRows (exactLowParent)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_4157528336894_slice_950 :
    (((nearLastSmallParentProducts 4157528336894).drop 950).take 475).all (exactLowParent 4157528336894) = true := by
  decide +kernel

theorem parent_4157528336894_slice_1425 :
    (((nearLastSmallParentProducts 4157528336894).drop 1425).take 472).all (checkLowParent 4157528336894) = true := by
  decide +kernel

theorem parent_4157528336894_exhausted : (nearLastSmallParentProducts 4157528336894).drop 1897 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
