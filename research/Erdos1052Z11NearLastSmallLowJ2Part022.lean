import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_57452357709564686_slice_0 :
    (((nearLastSmallParentProducts 57452357709564686).drop 0).take 475).all (checkLowParent 57452357709564686) = true := by
  decide +kernel

theorem parent_57452357709564686_slice_475 :
    (((nearLastSmallParentProducts 57452357709564686).drop 475).take 85).all (checkLowParent 57452357709564686) = true := by
  decide +kernel

theorem parent_57452357709564686_exhausted : (nearLastSmallParentProducts 57452357709564686).drop 560 = [] := by
  decide +kernel

theorem parent_145130582259315686_slice_0 :
    (((nearLastSmallParentProducts 145130582259315686).drop 0).take 475).all (checkLowParent 145130582259315686) = true := by
  decide +kernel

theorem parent_145130582259315686_slice_475 :
    (((nearLastSmallParentProducts 145130582259315686).drop 475).take 21).all (checkLowParent 145130582259315686) = true := by
  decide +kernel

theorem parent_145130582259315686_exhausted : (nearLastSmallParentProducts 145130582259315686).drop 496 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
