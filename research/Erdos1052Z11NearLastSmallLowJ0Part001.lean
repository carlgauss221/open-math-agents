import Erdos1052Z11NearLastSmallFastParents

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

open OMA.Erdos1052Z11NearLastSmallFastParents (nearLastSmallFastParents)

theorem parent_2_slice_1425 :
    (((nearLastSmallFastParents 2).drop 1425).take 475).all (checkLowParent 2) = true := by
  decide +kernel

theorem parent_2_slice_1900 :
    (((nearLastSmallFastParents 2).drop 1900).take 475).all (checkLowParent 2) = true := by
  decide +kernel

theorem parent_2_slice_2375 :
    (((nearLastSmallFastParents 2).drop 2375).take 475).all (checkLowParent 2) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
