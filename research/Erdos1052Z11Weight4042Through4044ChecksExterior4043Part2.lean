import Erdos1052Z11Weight4042Through4044ChecksKernel
import Erdos1052Z11ExteriorCatalogAt4043Data

namespace OMA.Erdos1052Z11Weight4042Through4044Checks

open OMA.Erdos1052Z11ExteriorCatalogAt4043Data (exteriorPrimeCatalog4043)

set_option maxRecDepth 26000
set_option maxHeartbeats 18000000
set_option exponentiation.threshold 7000

theorem weight_4043_exterior_part2_checked : weight4042Through4044ExteriorCheck 4043 (exteriorPrimeCatalog4043 |>.drop 504 |>.drop 504 |>.take 504) = true := by
  decide +kernel

#print axioms weight_4043_exterior_part2_checked

end OMA.Erdos1052Z11Weight4042Through4044Checks
