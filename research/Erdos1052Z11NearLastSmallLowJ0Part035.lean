import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_474812873632766_slice_0 :
    (((nearLastSmallParentProducts 474812873632766).drop 0).take 475).all (checkLowParent 474812873632766) = true := by
  decide +kernel

theorem parent_474812873632766_slice_475 :
    (((nearLastSmallParentProducts 474812873632766).drop 475).take 475).all (checkLowParent 474812873632766) = true := by
  decide +kernel

theorem parent_474812873632766_slice_950 :
    (((nearLastSmallParentProducts 474812873632766).drop 950).take 95).all (checkLowParent 474812873632766) = true := by
  decide +kernel

theorem parent_474812873632766_exhausted : (nearLastSmallParentProducts 474812873632766).drop 1045 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
