import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_62882616151454_exhausted : (nearLastSmallParentProducts 62882616151454).drop 1357 = [] := by
  decide +kernel

theorem parent_76661566955534_slice_0 :
    (((nearLastSmallParentProducts 76661566955534).drop 0).take 475).all (checkLowParent 76661566955534) = true := by
  decide +kernel

theorem parent_76661566955534_slice_475 :
    (((nearLastSmallParentProducts 76661566955534).drop 475).take 475).all (checkLowParent 76661566955534) = true := by
  decide +kernel

theorem parent_76661566955534_slice_950 :
    (((nearLastSmallParentProducts 76661566955534).drop 950).take 373).all (checkLowParent 76661566955534) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
