import Erdos1052Z11FarLatePrimeCatalogGenerator
import Erdos1052Z11NearSixCatalogData

namespace OMA.Erdos1052Z11NearSixthCorePrimeCatalog

open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (farPrimeShapeCandidates)
open OMA.Erdos1052Z11NearSixCatalogData (nearSixPrimeTree)

/-- Verify containment of all sieved sixth-position core rows. -/
def nearSixthCoreRowsCheck (Ms : List ℕ) : Bool :=
  Ms.all fun M => (farPrimeShapeCandidates (10 ^ 29) 27 M).all nearSixPrimeTree.contains

theorem near_sixth_core_check_of_chunks {Ms : List ℕ} {chunks : List (List ℕ)}
    (hCover : chunks.flatten = Ms) (hChecks : chunks.all nearSixthCoreRowsCheck = true) :
    nearSixthCoreRowsCheck Ms = true := by
  rw [← hCover]
  unfold nearSixthCoreRowsCheck
  rw [List.all_flatten]
  exact hChecks

end OMA.Erdos1052Z11NearSixthCorePrimeCatalog
