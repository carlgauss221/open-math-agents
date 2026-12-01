import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_4832425656235166_slice_0 :
    (((nearLastSmallParentProducts 4832425656235166).drop 0).take 475).all (checkLowParent 4832425656235166) = true := by
  decide +kernel

theorem parent_4832425656235166_slice_475 :
    (((nearLastSmallParentProducts 4832425656235166).drop 475).take 297).all (checkLowParent 4832425656235166) = true := by
  decide +kernel

theorem parent_4832425656235166_exhausted : (nearLastSmallParentProducts 4832425656235166).drop 772 = [] := by
  decide +kernel

theorem parent_57541523968855454_slice_0 :
    (((nearLastSmallParentProducts 57541523968855454).drop 0).take 475).all (checkLowParent 57541523968855454) = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
