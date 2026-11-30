import Erdos1052Z11NearPrimeShapeCatalogGenerator
import Erdos1052Z11NearEighthCoreOrderChecks
import Erdos1052Z11NearEightCatalogData
import Batteries.Tactic.OpenPrivate

namespace OMA.Erdos1052Z11NearEighthCorePrimeCatalog

open OMA.Erdos1052Z11NearPrimeShapeCatalogGenerator (nearPrimeShapeCandidatesWithBits)
open OMA.Erdos1052Z11NearEightCatalogData (nearEightPrimeTree)
open private eighthCoreMultiplierTree from Erdos1052Z11NearEighthCoreOrderChecks

/-- The multiplier list already covered by the eighth core order theorem. -/
def eighthCoreMultipliers : List ℕ := eighthCoreMultiplierTree.toList

/-- Verify containment of all sieved eighth-position core rows. -/
def nearEighthCoreRowsCheck (Ms : List ℕ) : Bool :=
  Ms.all fun M => (nearPrimeShapeCandidatesWithBits 105 (301 * 10 ^ 29) 29 M).all nearEightPrimeTree.contains

theorem near_eighth_core_check_of_chunks {Ms : List ℕ} {chunks : List (List ℕ)}
    (hCover : chunks.flatten = Ms) (hChecks : chunks.all nearEighthCoreRowsCheck = true) :
    nearEighthCoreRowsCheck Ms = true := by
  rw [← hCover]
  unfold nearEighthCoreRowsCheck
  rw [List.all_flatten]
  exact hChecks

end OMA.Erdos1052Z11NearEighthCorePrimeCatalog
