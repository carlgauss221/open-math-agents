import Erdos1052Z11FarSeedProductOrderThrough1294
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarOneSeedShapeThrough1294

open OMA.Erdos1052Z11FarSeedProductOrderThrough1294 (farSeedProductListCheck)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)

/-- Check the permitted cofactor products for each possible earlier exterior prime. -/
def oneSeedParentBlockCheck (ds : List ℕ) : Bool :=
  ds.all fun d => farSeedProductListCheck (oneExteriorProducts d)

end OMA.Erdos1052Z11FarOneSeedShapeThrough1294
