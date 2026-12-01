import Erdos1052Z11Weight4036And4037ChecksKernel
import Erdos1052Z11ExteriorCatalogAt4037Data

namespace OMA.Erdos1052Z11Weight4036And4037Checks

open OMA.Erdos1052Z11ExteriorCatalogAt4037Data (exteriorPrimeCatalog4037)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

theorem weight_4037_exterior_part10_checked : weight4036And4037ExteriorCheck 4037 (exteriorPrimeCatalog4037 |>.drop 253 |>.drop 340 |>.drop 430 |>.drop 430 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.drop 504 |>.take 504) = true := by
  decide +kernel

#print axioms weight_4037_exterior_part10_checked

end OMA.Erdos1052Z11Weight4036And4037Checks
