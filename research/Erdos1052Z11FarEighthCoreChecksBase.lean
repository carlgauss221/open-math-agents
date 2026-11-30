import Erdos1052Z11FarLatePrimeCatalogGenerator
import Erdos1052Z11FarNineCatalogData

namespace OMA.Erdos1052Z11FarEighthPrimeCatalog

open OMA.Erdos1052Z11FarNineCatalogData (farEighthPrimeTree)
open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (farPrimeShapeCandidates)

/-- Verify that every generated core candidate is contained in the eighth-prime tree. -/
def farEighthCoreRowsCheck (multipliers : List ℕ) : Bool :=
  multipliers.all fun M => (farPrimeShapeCandidates (11 * 10 ^ 27) 26 M).all farEighthPrimeTree.contains

theorem far_eighth_core_rows_of_chunks {multipliers : List ℕ} {chunks : List (List ℕ)}
    (hCover : chunks.flatten = multipliers)
    (hChecks : chunks.all farEighthCoreRowsCheck = true) :
    farEighthCoreRowsCheck multipliers = true := by
  rw [← hCover]
  unfold farEighthCoreRowsCheck
  rw [List.all_flatten]
  exact hChecks

end OMA.Erdos1052Z11FarEighthPrimeCatalog
