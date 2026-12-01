import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ4

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

def group012 : List ℕ := [
  17560800453377198006, 842465452428441390494
]

theorem group012_checked : group012.all checkLowMultiplier = true := by
  decide +kernel

def group013 : List ℕ := [
  1684930904753133111866, 1684930904856025374746, 25484576509730312825246, 57036830953698303235286, 57036994137847562061014, 63827211675708988034462
]

theorem group013_checked : group013.all checkLowMultiplier = true := by
  decide +kernel

def group014 : List ℕ := [
  69535041839061544556294, 91093674929956881868862, 135039003515031905739362, 164628990381737466351602, 164629461390404841152498, 215670535851415374117146,
  262929399882947006960234, 431342268341771663918294, 728749408974666380458454, 742716644607894860303774, 1021232464495094774997602, 1021235386272972816806498
]

theorem group014_checked : group014.all checkLowMultiplier = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ4
