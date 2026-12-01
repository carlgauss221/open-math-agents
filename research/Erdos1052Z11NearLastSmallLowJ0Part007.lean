import Erdos1052Z11NearLastSmallParentTable2
import Erdos1052Z11NearLastSmallFastParents

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

open OMA.Erdos1052Z11NearLastSmallParentTable2 (parent_table_drop_2)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

open OMA.Erdos1052Z11NearLastSmallFastParents (nearLastSmallFastParents)

theorem parent_2_slice_9975 :
    (((nearLastSmallFastParents 2).drop 9975).take 475).all (checkLowParent 2) = true := by
  rw [parent_table_drop_2 (by decide)]
  decide +kernel

theorem parent_2_slice_10450 :
    (((nearLastSmallFastParents 2).drop 10450).take 475).all (checkLowParent 2) = true := by
  rw [parent_table_drop_2 (by decide)]
  decide +kernel

theorem parent_2_slice_10925 :
    (((nearLastSmallFastParents 2).drop 10925).take 475).all (checkLowParent 2) = true := by
  rw [parent_table_drop_2 (by decide)]
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
