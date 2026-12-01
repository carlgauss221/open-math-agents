import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

def group017 : List ℕ := [
  574669767264971442614, 752840288677329602222, 1116024822438280212722
]

theorem group017_checked : group017.all checkLowMultiplier = true := by
  decide +kernel

def group018 : List ℕ := [
  1360570168444111292162, 1360574061077725959938, 1782401122738970034026, 2172970246966504189754
]

theorem group018_checked : group018.all checkLowMultiplier = true := by
  decide +kernel

def group019 : List ℕ := [
  3564812135055964164614, 6022722388220383309574, 6138154087668552564494, 8439937723099956818162, 8439961870024568733938
]

theorem group019_checked : group019.all checkLowMultiplier = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
