import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_829997576342_slice_1425 :
    (((nearLastSmallParentProducts 829997576342).drop 1425).take 475).all (checkLowParent 829997576342) = true := by
  decide +kernel

theorem parent_829997576342_slice_1900 :
    (((nearLastSmallParentProducts 829997576342).drop 1900).take 422).all (checkLowParent 829997576342) = true := by
  decide +kernel

theorem parent_829997576342_exhausted : (nearLastSmallParentProducts 829997576342).drop 2322 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
