import Erdos1052Z11NearLastSmallLowPowersSupport

namespace OMA.Erdos1052Z11NearLastSmallLowJ2

open OMA.Erdos1052Z11NearLastSmallLowPowersSupport
open OMA.Erdos1052Z11NearLastSmallParentProducts (nearLastSmallParentProducts)

set_option maxRecDepth 44000
set_option maxHeartbeats 0

def group013 : List ℕ := [
  6962524400235052814
]

theorem group013_checked : group013.all checkLowMultiplier = true := by
  decide +kernel

def group014 : List ℕ := [
  13925048799612670346
]

theorem group014_checked : group014.all checkLowMultiplier = true := by
  decide +kernel

def group015 : List ℕ := [
  13925048800463019626, 210616334791159610126
]

theorem group015_checked : group015.all checkLowMultiplier = true := by
  decide +kernel

def group016 : List ℕ := [
  471378768212382671366, 471380116841715388934, 527497617154619735822
]

theorem group016_checked : group016.all checkLowMultiplier = true := by
  decide +kernel

end OMA.Erdos1052Z11NearLastSmallLowJ2
