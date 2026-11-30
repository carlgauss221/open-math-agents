import Erdos1052Z11NearPrimeShapeCatalogGenerator
import Erdos1052Z11NearSeventhCoreOrderChecks
import Erdos1052Z11NearSevenCatalogData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearSeventhCorePrimeCatalog

open OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator (nearPrimeShapeCandidates)
open OMA.Erdos1052Z11NearSevenCatalogData (nearSevenPrimeTree)
open private seventhCoreMultiplierTree from Erdos1052Z11NearSeventhCoreOrderChecks

/-- The multiplier list already covered by the seventh core order theorem. -/
def seventhCoreMultipliers : List ℕ := seventhCoreMultiplierTree.toList

/-- Verify containment of all sieved seventh-position core rows. -/
def nearSeventhCoreRowsCheck (Ms : List ℕ) : Bool :=
  Ms.all fun M => (nearPrimeShapeCandidates (1191 * 10 ^ 27) 28 M).all nearSevenPrimeTree.contains

theorem near_seventh_core_check_of_chunks {Ms : List ℕ} {chunks : List (List ℕ)}
    (hCover : chunks.flatten = Ms) (hChecks : chunks.all nearSeventhCoreRowsCheck = true) :
    nearSeventhCoreRowsCheck Ms = true := by
  rw [← hCover]
  unfold nearSeventhCoreRowsCheck
  rw [List.all_flatten]
  exact hChecks

end OMA.Erdos1052Z11NearSeventhCorePrimeCatalog
