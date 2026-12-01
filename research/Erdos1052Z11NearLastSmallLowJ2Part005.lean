import Erdos1052Z11NearLastSmallParentTable242

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

open OMA.Erdos1052Z11NearLastSmallFastParents (nearLastSmallFastParents)
open OMA.Erdos1052Z11NearLastSmallParentTable242 (parent_table_drop_242)

theorem parent_242_slice_7125 :
    (((nearLastSmallFastParents 242).drop 7125).take 475).all (checkLowParent 242) = true := by
  decide +kernel

theorem parent_242_slice_7600 :
    (((nearLastSmallFastParents 242).drop 7600).take 475).all (checkLowParent 242) = true := by
  rw [parent_table_drop_242 (by decide)]
  decide +kernel

theorem parent_242_slice_8075 :
    (((nearLastSmallFastParents 242).drop 8075).take 231).all (checkLowParent 242) = true := by
  rw [parent_table_drop_242 (by decide)]
  decide +kernel

theorem parent_242_exhausted : (nearLastSmallFastParents 242).drop 8306 = [] := by
  rw [parent_table_drop_242 (by decide)]
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
