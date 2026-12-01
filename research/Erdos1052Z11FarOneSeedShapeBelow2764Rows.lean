import Erdos1052Z11SeedProductOrderBelow2764
import Erdos1052Z11FarSmallBinaryOneExteriorSupport

namespace OMA.Erdos1052Z11FarOneSeedShapeBelow2764

open OMA.Erdos1052Z11SeedProductOrderBelow2764 (seedProductListCheck)
open OMA.Erdos1052Z11FarSmallBinaryOneExteriorChecks (oneExteriorProducts)

/-- Check the permitted cofactor products for each possible earlier exterior prime. -/
def oneSeedParentBlockCheck (ds : List ℕ) : Bool :=
  ds.all fun d => seedProductListCheck (oneExteriorProducts d)

end OMA.Erdos1052Z11FarOneSeedShapeBelow2764
