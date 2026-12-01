import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

theorem parent_115083047937710906_slice_0 :
    (((nearLastSmallParentProducts 115083047937710906).drop 0).take 475).all (checkLowParent 115083047937710906) = true := by
  decide +kernel

theorem parent_115083047937710906_slice_475 :
    (((nearLastSmallParentProducts 115083047937710906).drop 475).take 36).all (checkLowParent 115083047937710906) = true := by
  decide +kernel

theorem parent_115083047937710906_exhausted : (nearLastSmallParentProducts 115083047937710906).drop 511 = [] := by
  decide +kernel

def group016 : List ℕ := [
  1740630866042641406
]

theorem group016_checked : group016.all checkLowMultiplier = true := by
  decide +kernel

def group017 : List ℕ := [
  3895692299275889846
]

theorem group017_checked : group017.all checkLowMultiplier = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
