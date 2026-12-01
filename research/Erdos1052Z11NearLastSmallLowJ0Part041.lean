import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

def group027 : List ℕ := [
  29461257314512100534, 49774565191903994294
]

theorem group027_checked : group027.all checkLowMultiplier = true := by
  decide +kernel

def group028 : List ℕ := [
  50728546179078946814, 69751551430578155522
]

theorem group028_checked : group028.all checkLowMultiplier = true := by
  decide +kernel

def group029 : List ℕ := [
  69751750991938584578, 81018464685185302526
]

theorem group029_checked : group029.all checkLowMultiplier = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
