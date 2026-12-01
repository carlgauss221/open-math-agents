import Erdos1052Z11FarShortElevenCatalogKernel
import Erdos1052Z11FarSmallBinaryMultiplierData
import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic

namespace OMA.Erdos1052Z11FarShortElevenCatalogSuccessors

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)
open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorProducts)

def shortCatalogOneParentCheck (ds : List ℕ) : Bool :=
  ds.all (fun d => shortCatalogProductCheck (oneExteriorProducts d))

def shortCatalogTwoLeftCheck (d : ℕ) : Bool :=
  shortCatalogProductCheck (twoExteriorProducts [d])

/-- The odd multiplier uses free core factors and at most two cataloged exteriors. -/
def ShortElevenCatalogMultiplier (b j M : ℕ) : Prop :=
  (j ≤ 42 ∧ M ∈ farSmallBinaryCoreMultiplierList b) ∨
  (j ≤ 23 ∧ ∃ d ∈ farNinePrimeList, ∃ f ∈ farTwoFreeMultiplierList, M = d * f) ∨
  (j ≤ 4 ∧ ∃ d ∈ farNinePrimeList, ∃ f ∈ farNinePrimeList, d ≠ f ∧ M = d * f)

end OMA.Erdos1052Z11FarShortElevenCatalogSuccessors
