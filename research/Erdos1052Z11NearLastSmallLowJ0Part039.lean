import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

def group018 : List ℕ := [
  3895703444972854454
]

theorem group018_checked : group018.all checkLowMultiplier = true := by
  decide +kernel

def group019 : List ℕ := [
  4359484439294377982
]

theorem group019_checked : group019.all checkLowMultiplier = true := by
  decide +kernel

def group020 : List ℕ := [
  4749336919545218534
]

theorem group020_checked : group020.all checkLowMultiplier = true := by
  decide +kernel

def group021 : List ℕ := [
  6221820567581236382
]

theorem group021_checked : group021.all checkLowMultiplier = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
