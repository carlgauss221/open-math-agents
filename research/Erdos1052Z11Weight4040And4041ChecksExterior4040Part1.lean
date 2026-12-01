import Erdos1052Z11Weight4040And4041ChecksKernel
import Erdos1052Z11ExteriorCatalogAt4041Data

namespace OMA.Erdos1052Z11Weight4040And4041Checks

open OMA.Erdos1052Z11ExteriorCatalogAt4041Data (exteriorPrimeCatalog4041)

set_option maxRecDepth 30000
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 7000

theorem weight_4040_exterior_part1_checked : weight4040And4041ExteriorCheck 4040 (exteriorPrimeCatalog4041 |>.drop 256 |>.take 248) = true := by
  decide +kernel

#print axioms weight_4040_exterior_part1_checked

end OMA.Erdos1052Z11Weight4040And4041Checks
