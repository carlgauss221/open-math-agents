import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

def group022 : List ℕ := [
  9223345639985786882
]

theorem group022_checked : group022.all checkLowMultiplier = true := by
  decide +kernel

def group023 : List ℕ := [
  11244381557389349522
]

theorem group023_checked : group023.all checkLowMultiplier = true := by
  decide +kernel

def group024 : List ℕ := [
  11244413727915090578
]

theorem group024_checked : group024.all checkLowMultiplier = true := by
  decide +kernel

def group025 : List ℕ := [
  14730587791231157306
]

theorem group025_checked : group025.all checkLowMultiplier = true := by
  decide +kernel

def group026 : List ℕ := [
  17958431793111604874
]

theorem group026_checked : group026.all checkLowMultiplier = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
