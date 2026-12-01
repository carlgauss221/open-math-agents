import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_62882436242846_slice_475 :
    (((nearLastSmallParentProducts 62882436242846).drop 475).take 475).all (checkLowParent 62882436242846) = true := by
  decide +kernel

theorem parent_62882436242846_slice_950 :
    (((nearLastSmallParentProducts 62882436242846).drop 950).take 407).all (checkLowParent 62882436242846) = true := by
  decide +kernel

theorem parent_62882436242846_exhausted : (nearLastSmallParentProducts 62882436242846).drop 1357 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
