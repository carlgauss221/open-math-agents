import Erdos1052Z11Weight4038And4039ChecksKernel
import Erdos1052Z11ExteriorCatalogAt4039Data

namespace OMA.Erdos1052Z11Weight4038And4039Checks

open OMA.Erdos1052Z11ExteriorCatalogAt4039Data (exteriorPrimeCatalog4039)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

theorem weight_4039_exterior_part9_checked : weight4038And4039ExteriorCheck 4039 (exteriorPrimeCatalog4039 |>.drop 256 |>.drop 248 |>.drop 252 |>.drop 252 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504) = true := by
  decide +kernel

#print axioms weight_4039_exterior_part9_checked

end OMA.Erdos1052Z11Weight4038And4039Checks
