import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ0

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

def group033 : List ℕ := [
  299378404219514122166, 708798946908341688578, 708800974804197976322
]

theorem group033_checked : group033.all checkLowMultiplier = true := by
  decide +kernel

def group034 : List ℕ := [
  864114706316069327762, 891203123142730227458, 1132024689674272192826
]

theorem group034_checked : group034.all checkLowMultiplier = true := by
  decide +kernel

def group035 : List ℕ := [
  3564812135273653558454, 3771040931379492368054, 5360307374122773653762, 8439937723615351418882, 8439961870539964809218
]

theorem group035_checked : group035.all checkLowMultiplier = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ0
