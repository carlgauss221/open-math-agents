import Erdos1052Z11NearLastSmallFastParents

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

open OMA.Erdos1052Z11NearLastSmallFastParents (nearLastSmallFastParents)

theorem parent_242_slice_0 :
    (((nearLastSmallFastParents 242).drop 0).take 475).all (checkLowParent 242) = true := by
  decide +kernel

theorem parent_242_slice_475 :
    (((nearLastSmallFastParents 242).drop 475).take 475).all (checkLowParent 242) = true := by
  decide +kernel

theorem parent_242_slice_950 :
    (((nearLastSmallFastParents 242).drop 950).take 475).all (checkLowParent 242) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
