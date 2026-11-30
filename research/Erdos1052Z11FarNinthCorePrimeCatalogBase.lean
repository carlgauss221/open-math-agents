import Erdos1052Z11FarLatePrimeCatalogGenerator
import Erdos1052Z11FarNineCatalogData

namespace OMA.Erdos1052Z11FarNinthCorePrimeCatalog

open OMA.Erdos1052Z11FarLatePrimeCatalogGenerator (farPrimeShapeCandidates)
open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeTree)

/-- Check that each sieved core shape is covered by the ninth-prime tree. -/
def farNinthCoreRowsCheck (Ms : List ℕ) : Bool :=
  Ms.all fun M => (farPrimeShapeCandidates (18 * 10 ^ 28) 27 M).all farNinePrimeTree.contains

theorem far_ninth_core_check_of_chunks {Ms : List ℕ} {chunks : List (List ℕ)}
    (hCover : chunks.flatten = Ms) (hChecks : chunks.all farNinthCoreRowsCheck = true) :
    farNinthCoreRowsCheck Ms = true := by
  rw [← hCover]
  unfold farNinthCoreRowsCheck
  rw [List.all_flatten]
  exact hChecks

end OMA.Erdos1052Z11FarNinthCorePrimeCatalog
