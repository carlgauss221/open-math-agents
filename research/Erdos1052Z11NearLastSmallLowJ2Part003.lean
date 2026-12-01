import Erdos1052Z11NearLastSmallFastParents

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

open OMA.Erdos1052Z11NearLastSmallFastParents (nearLastSmallFastParents)

theorem parent_242_slice_4275 :
    (((nearLastSmallFastParents 242).drop 4275).take 475).all (checkLowParent 242) = true := by
  decide +kernel

theorem parent_242_slice_4750 :
    (((nearLastSmallFastParents 242).drop 4750).take 475).all (checkLowParent 242) = true := by
  decide +kernel

theorem parent_242_slice_5225 :
    (((nearLastSmallFastParents 242).drop 5225).take 475).all (checkLowParent 242) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
