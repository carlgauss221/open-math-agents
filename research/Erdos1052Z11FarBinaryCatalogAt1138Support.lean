import Erdos1052Z11FarBinaryCatalogAt1138Kernel
import Erdos1052Z11FarSmallBinaryMultiplierData
import Erdos1052Z11FarSmallBinaryOneExteriorSupport
import Erdos1052Z11FarSmallBinaryTwoExteriorArithmetic
import Erdos1052Z11FarShortElevenCatalogSupport

namespace OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors

open OMA.Erdos1052Z11FarNineCatalogData (farNinePrimeList farTwoFreeMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryMultiplierData (farSmallBinaryCoreMultiplierList)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)
open OMA.Erdos1052Z11FarSmallBinaryTwoExteriorChecks (twoExteriorProducts)

def binaryCatalogAt1138OneParentCheck (ds : List ℕ) : Bool :=
  ds.all (fun d => binaryCatalogAt1138ProductCheck (oneExteriorProducts d))

def binaryCatalogAt1138TwoLeftCheck (d : ℕ) : Bool :=
  binaryCatalogAt1138ProductCheck (twoExteriorProducts [d])

end OMA.Erdos1052Z11FarBinaryCatalogAt1138Successors
