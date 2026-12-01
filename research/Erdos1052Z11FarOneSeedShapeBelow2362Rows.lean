import Erdos1052Z11SeedProductOrderBelow2362
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarOneSeedShapeBelow2362

open OMA.Erdos1052Z11SeedProductOrderBelow2362 (seedProductListCheck)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)

/-- Check the permitted cofactor products for each possible earlier exterior prime. -/
def oneSeedParentBlockCheck (ds : List ℕ) : Bool :=
  ds.all fun d => seedProductListCheck (oneExteriorProducts d)

end OMA.Erdos1052Z11FarOneSeedShapeBelow2362
