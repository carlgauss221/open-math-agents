import Erdos1052Z11NearLastSmallParentTable2
import Erdos1052Z11NearLastSmallFastParents

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

open OMA.Erdos1052Z11NearLastSmallParentTable2 (parent_table_drop_2)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

open OMA.Erdos1052Z11NearLastSmallFastParents (nearLastSmallFastParents)

theorem parent_2_slice_11400 :
    (((nearLastSmallFastParents 2).drop 11400).take 475).all (checkLowParent 2) = true := by
  rw [parent_table_drop_2 (by decide)]
  decide +kernel

theorem parent_2_slice_11875 :
    (((nearLastSmallFastParents 2).drop 11875).take 42).all (checkLowParent 2) = true := by
  rw [parent_table_drop_2 (by decide)]
  decide +kernel

theorem parent_2_exhausted : (nearLastSmallFastParents 2).drop 11917 = [] := by
  rw [parent_table_drop_2 (by decide)]
  decide +kernel

theorem parent_1814078282_slice_0 :
    (((nearLastSmallParentProducts 1814078282).drop 0).take 475).all (checkLowParent 1814078282) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
