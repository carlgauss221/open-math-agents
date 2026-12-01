import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_633566669054_slice_1425 :
    (((nearLastSmallParentProducts 633566669054).drop 1425).take 475).all (checkLowParent 633566669054) = true := by
  decide +kernel

theorem parent_633566669054_slice_1900 :
    (((nearLastSmallParentProducts 633566669054).drop 1900).take 475).all (checkLowParent 633566669054) = true := by
  decide +kernel

theorem parent_633566669054_slice_2375 :
    (((nearLastSmallParentProducts 633566669054).drop 2375).take 16).all (checkLowParent 633566669054) = true := by
  decide +kernel

theorem parent_633566669054_exhausted : (nearLastSmallParentProducts 633566669054).drop 2391 = [] := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
