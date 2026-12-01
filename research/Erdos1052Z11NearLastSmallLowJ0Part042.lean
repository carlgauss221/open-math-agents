import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

def group030 : List ℕ := [
  85035878851719701138, 111400388935270306874
]

theorem group030_checked : group030.all checkLowMultiplier = true := by
  decide +kernel

def group031 : List ℕ := [
  117844703871738105602, 117845041029105098498
]

theorem group031_checked : group031.all checkLowMultiplier = true := by
  decide +kernel

def group032 : List ℕ := [
  143667456224648493458, 188210091044917778234
]

theorem group032_checked : group032.all checkLowMultiplier = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
